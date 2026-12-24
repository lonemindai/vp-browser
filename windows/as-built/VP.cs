using System;
using System.IO;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Imaging;
using System.Windows.Forms;
using System.Security.Cryptography;
class VP : Form {
    readonly PictureBox page=new PictureBox();
    readonly Label status=new Label();
    readonly Process worker=new Process();
    readonly bool test;
    int frames;
    bool closing;
    readonly Timer watchdog=new Timer {Interval=60000};
    static string Root=AppDomain.CurrentDomain.BaseDirectory;
    static string Hash(string path) {
        using(var sha=SHA256.Create()) using(var file=File.OpenRead(path))
            return BitConverter.ToString(sha.ComputeHash(file)).Replace("-","").ToLowerInvariant();
    }
    void Log(string msg) {
        if(test) File.AppendAllText(Root+"windows.log",DateTimeOffset.Now.ToString("o")+" "+msg+Environment.NewLine);
    }
    VP(bool verify) {
        test=verify;
        Text="VP Browser   /   B9";
        StartPosition=FormStartPosition.CenterScreen;
        FormBorderStyle=FormBorderStyle.FixedSingle; MaximizeBox=false;
        ClientSize=new Size(800,684);
        BackColor=Color.FromArgb(19,36,47);
        Font=new Font("Segoe UI",14,GraphicsUnit.Pixel);
        AutoScaleMode=AutoScaleMode.None; ClientSize=new Size(800,684);
        var title=new Label {Text="   VP   /   B9          https://lonemind.ai/                                      Static HTML   ·   No JavaScript",
            ForeColor=Color.White, TextAlign=ContentAlignment.MiddleLeft, Bounds=new Rectangle(0,0,800,46)};
        page.Bounds=new Rectangle(0,46,800,600); page.BackColor=Color.White;
        status.Bounds=new Rectangle(14,646,780,38); status.ForeColor=Color.LightCyan;
        status.TextAlign=ContentAlignment.MiddleLeft; status.Text="Connecting to lonemind.ai over HTTPS...";
        var panel=new Panel {Dock=DockStyle.Fill}; Controls.Add(panel); panel.Controls.AddRange(new Control[]{title,page,status});
        MouseWheel+=(s,e)=>Send(e.Delta>0?"key Up":"key Down");
        page.MouseClick+=(s,e)=>Send("click "+e.X+" "+e.Y);
        Shown+=(s,e)=>Start();
        watchdog.Tick+=(s,e)=>{watchdog.Stop(); Log("timeout"); if(test)Close(); else status.Text="No response. Close this window and retry.";};
        FormClosing+=(s,e)=>{closing=true; Send("quit");};
    }
    void Send(string msg) {
        try { if(!worker.HasExited) {worker.StandardInput.WriteLine(msg); worker.StandardInput.Flush();} }
        catch(InvalidOperationException){} catch(IOException){}
    }
    protected override bool ProcessCmdKey(ref Message msg,Keys key) {
        if(key==Keys.Escape) {Close();return true;}
        switch(key) {
            case Keys.Up: case Keys.Down: case Keys.Home: case Keys.End:
            case Keys.Tab: case Keys.PageDown: case Keys.PageUp: case Keys.Enter:
                Send("key "+(key==Keys.Enter?"Return":key==Keys.PageDown?"Next":key==Keys.PageUp?"Prior":key.ToString()));return true;
        }
        return base.ProcessCmdKey(ref msg,key);
    }
    void Start() {
        try {
            var self=Process.GetCurrentProcess();
            if(test)File.WriteAllText(Root+"windows.log","");
            Log(Application.ExecutablePath+" SHA256="+Hash(Application.ExecutablePath)+" pid="+self.Id+" session="+self.SessionId+" hwnd="+Handle+" visible="+Visible);
            if(Hash(Root+"bridge.py")!="BRIDGE_HASH")throw new Exception("Bridge identity mismatch");
            var info=new ProcessStartInfo(Path.Combine(Environment.SystemDirectory,"wsl.exe"),
                "-d OpenClawGateway -u openclaw -- /usr/bin/xvfb-run -a -s \"-screen 0 800x600x24 -nolisten tcp\" /usr/bin/python3 -P /mnt/f/toolsmith/vp-20261220/bridge.py"+(test?" --test":""));
            info.UseShellExecute=false; info.CreateNoWindow=true;
            info.RedirectStandardInput=info.RedirectStandardOutput=info.RedirectStandardError=true;
            worker.StartInfo=info;
            worker.OutputDataReceived+=(s,e)=>Dispatch(e.Data);
            worker.ErrorDataReceived+=(s,e)=>{if(e.Data!=null)Dispatch(e.Data);};
            worker.Start(); Log("wsl pid="+worker.Id); worker.BeginOutputReadLine(); worker.BeginErrorReadLine();
            watchdog.Start();
        } catch(Exception ex) {Fail(ex.Message);}
    }
    void Dispatch(string line) {
        if(!IsHandleCreated||IsDisposed)return;
        try {BeginInvoke((Action)(()=>Receive(line)));} catch(InvalidOperationException){}
    }
    void Fail(string reason) {
        Log("Failure: "+reason); status.Text="Could not load the page. "+reason;
        if(test)Close();
    }
    void Receive(string line) {
        if(closing)return;
        if(line==null) {
            if(frames==0)Fail("Check HTTPS, WSL and package files.");
            else Close();
            return;
        }
        if(!line.StartsWith("PNG ")) {
            Log(line);
            if(line.StartsWith("VP NAV"))status.Text="Only the homepage is fetched. Linked pages are not available in this package.";
            return;
        }
        try {
            using(var stream=new MemoryStream(Convert.FromBase64String(line.Substring(4))))
            using(var bitmap=new Bitmap(stream)) {
                if(bitmap.Width!=800||bitmap.Height!=600)throw new Exception("Unexpected frame size");
                var old=page.Image; page.Image=new Bitmap(bitmap); if(old!=null)old.Dispose();
            }
            frames++;
            status.Text="Scroll with wheel or PgUp / PgDn     ·     Home / End     ·     Homepage only, no linked pages     ·     Esc closes";
            Refresh();
            if(!test) {watchdog.Stop();return;}
            using(var capture=new Bitmap(800,684)){
                page.Parent.DrawToBitmap(capture,page.Parent.ClientRectangle);
                capture.Save(Root+"window"+frames+".png",ImageFormat.Png);
            }
            Log("painted frame "+frames);
            if(frames==1) Send("key Next");
            if(frames==2) Send("quit");
        } catch(Exception ex) {Fail(ex.Message);}
    }
    [STAThread] static int Main(string[] args) {
        Application.EnableVisualStyles();
        using(var form=new VP(args.Length==1&&args[0]=="--test")){
            Application.Run(form);
            try {
                if(!form.worker.WaitForExit(20000))return 3;
                form.Log("wsl exit="+form.worker.ExitCode+" frames="+form.frames);
                return form.worker.ExitCode==0 && (!form.test||form.frames==2)?0:1;
            } catch(InvalidOperationException){return 2;}
        }
    }
}
