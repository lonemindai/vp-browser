using System;
using System.IO;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Imaging;
using System.Windows.Forms;
using System.Security.Cryptography;
// Portable copy for the v0.2 download. The original is windows/as-built/VP.cs. This one starts the
// person's default WSL distribution in the folder the .exe sits in, and passes on every key, typed
// character and mouse button that the VP-B9 engine handles.
class VP : Form {
    readonly PictureBox page=new PictureBox();
    readonly Label status=new Label();
    readonly Process worker=new Process();
    readonly bool test;
    int frames;
    string last="";
    bool closing;
    readonly Timer watchdog=new Timer {Interval=60000};
    Action[] steps;   // --test: one input per painted frame, through the same handlers as real input
    void Key(Keys k) {if(!Forward(k))throw new Exception("key "+k);}
    void Type(char c) {OnKeyPress(new KeyPressEventArgs(c));}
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
        var title=new Label {Text="   VP   /   B9          v0.2                                                Local pages + lonemind.ai homepage   ·   No JavaScript",
            ForeColor=Color.White, TextAlign=ContentAlignment.MiddleLeft, Bounds=new Rectangle(0,0,800,46)};
        page.Bounds=new Rectangle(0,46,800,600); page.BackColor=Color.White;
        status.Bounds=new Rectangle(14,646,780,38); status.ForeColor=Color.LightCyan;
        status.TextAlign=ContentAlignment.MiddleLeft; status.Text="Starting the browser engine in WSL...";
        var panel=new Panel {Dock=DockStyle.Fill}; Controls.Add(panel); panel.Controls.AddRange(new Control[]{title,page,status});
        MouseWheel+=(s,e)=>Send(e.Delta>0?"key Up":"key Down");
        KeyPreview=true;
        page.MouseClick+=(s,e)=>{
            int b=e.Button==MouseButtons.Left?1:e.Button==MouseButtons.XButton1?8:e.Button==MouseButtons.XButton2?9:0;
            if(b!=0)Send("click "+e.X+" "+e.Y+" "+b);
        };
        KeyPress+=(s,e)=>{ if(e.KeyChar>=32&&e.KeyChar!=127&&!char.IsSurrogate(e.KeyChar)) {Send("char "+(int)e.KeyChar); e.Handled=true;} };
        steps=new Action[]{                       // start page: Tab to link 1 (forms), Enter
            ()=>Key(Keys.Tab), ()=>Key(Keys.Enter),
            ()=>Key(Keys.Tab), ()=>Type('H'), ()=>Type('i'), ()=>Type('!'),
            ()=>Key(Keys.Back), ()=>Key(Keys.Left), ()=>Key(Keys.Delete), ()=>Type('o'),
            ()=>Key(Keys.Enter),                  // submit the form
            ()=>Key(Keys.Back),                   // Back: the field is restored
            ()=>Key(Keys.Back|Keys.Shift),        // Forward
        };
        Shown+=(s,e)=>Start();
        watchdog.Tick+=(s,e)=>{watchdog.Stop(); Log("timeout"); if(test)Close(); else status.Text="No response. Close this window and retry.";};
        FormClosing+=(s,e)=>{closing=true; Send("quit");};
    }
    void Send(string msg) {
        try { if(!worker.HasExited) {worker.StandardInput.WriteLine(msg); worker.StandardInput.Flush();} }
        catch(InvalidOperationException){} catch(IOException){}
    }
    bool Forward(Keys key) {
        if(key==Keys.Escape) {Close();return true;}
        bool shift=(key&Keys.Shift)!=0; string name=null;
        switch(key&~Keys.Shift) {
            case Keys.Up: case Keys.Down: case Keys.Left: case Keys.Right: case Keys.Home: case Keys.End:
            case Keys.Tab: case Keys.Delete: name=(key&~Keys.Shift).ToString(); break;
            case Keys.PageUp: name="Prior"; break;
            case Keys.PageDown: name="Next"; break;
            case Keys.Enter: name="Return"; break;
            case Keys.Back: name="BackSpace"; break;
        }
        if(name==null)return false;
        Send("key "+name+(shift?" shift":""));
        return true;
    }
    protected override bool ProcessCmdKey(ref Message msg,Keys key) {
        if(Forward(key))return true;
        return base.ProcessCmdKey(ref msg,key);
    }
    void Start() {
        try {
            var self=Process.GetCurrentProcess();
            if(test)File.WriteAllText(Root+"windows.log","");
            Log(Application.ExecutablePath+" SHA256="+Hash(Application.ExecutablePath)+" pid="+self.Id+" session="+self.SessionId+" hwnd="+Handle+" visible="+Visible);
            if(Hash(Root+"bridge.py")!="BRIDGE_HASH")throw new Exception("Bridge identity mismatch");
            var info=new ProcessStartInfo(Path.Combine(Environment.SystemDirectory,"wsl.exe"),
                "--cd \""+Root.TrimEnd('\\')+"\" -- sh ./start.sh"+(test?" --test":""));
            info.EnvironmentVariables["WSL_UTF8"]="1";
            info.StandardOutputEncoding=info.StandardErrorEncoding=System.Text.Encoding.UTF8;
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
            if(frames==0)Fail(last==""?"Is WSL2 installed, with a Linux distribution?":last);
            else Close();
            return;
        }
        if(!line.StartsWith("PNG ")) {
            Log(line);
            if(line.StartsWith("VP MISSING")||frames==0&&line.Trim()!="")last=line.Replace("VP MISSING","Missing");
            if(line.StartsWith("VP NAVBLOCKED")||line.StartsWith("VP SUBMITBLOCKED"))status.Text="That goes to another website. This build opens only its own local pages.";
            if(line.StartsWith("VP NAVERROR"))status.Text="That page is not in this package.";
            return;
        }
        try {
            using(var stream=new MemoryStream(Convert.FromBase64String(line.Substring(4))))
            using(var bitmap=new Bitmap(stream)) {
                if(bitmap.Width!=800||bitmap.Height!=600)throw new Exception("Unexpected frame size");
                var old=page.Image; page.Image=new Bitmap(bitmap); if(old!=null)old.Dispose();
            }
            frames++;
            status.Text="Tab / Enter: links and fields   ·   Backspace: back   ·   Shift+Backspace: forward   ·   PgUp / PgDn   ·   Esc closes";
            Refresh();
            if(!test) {watchdog.Stop();return;}
            using(var capture=new Bitmap(800,684)){
                page.Parent.DrawToBitmap(capture,page.Parent.ClientRectangle);
                capture.Save(Root+"window"+frames+".png",ImageFormat.Png);
            }
            Log("painted frame "+frames);
            if(frames<=steps.Length) steps[frames-1](); else Send("quit");
        } catch(Exception ex) {Fail(ex.Message);}
    }
    [STAThread] static int Main(string[] args) {
        Application.EnableVisualStyles();
        using(var form=new VP(args.Length==1&&args[0]=="--test")){
            Application.Run(form);
            try {
                if(!form.worker.WaitForExit(20000))return 3;
                form.Log("wsl exit="+form.worker.ExitCode+" frames="+form.frames);
                return form.worker.ExitCode==0 && (!form.test||form.frames==form.steps.Length+1)?0:1;
            } catch(InvalidOperationException){return 2;}
        }
    }
}
