"""Local VP-B9 transport. Only TLS GET of the fixed origin; no HTML substitution."""
import base64,ctypes as C,hashlib,io,os,ssl,subprocess,sys,tempfile,threading,urllib.request
from pathlib import Path
from PIL import Image,ImageGrab
root=Path(__file__).resolve().parent
url='https://lonemind.ai/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def log(*args):
    print(*args,file=sys.stderr,flush=True)
class Direct(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args):
        raise ValueError('redirect refused')
def fetch():
    ctx=ssl.create_default_context()
    assert ctx.check_hostname and ctx.verify_mode==ssl.CERT_REQUIRED
    op=urllib.request.build_opener(Direct(),urllib.request.HTTPSHandler(context=ctx))
    with op.open(url,timeout=12) as r:
        if r.status!=200 or r.geturl()!=url or r.headers.get_content_type()!='text/html':
            raise ValueError('expected HTML 200 at fixed origin')
        body=r.read(524289)
        if not 0<len(body)<=524288: raise ValueError('unexpected size')
        log('GET',url,r.status,'TLS CERT_REQUIRED hostname=True redirects=off bytes=',len(body),'sha256=',sha(body))
        return body

def restrict_reads():
    # Landlock on x86-64 WSL: do not expose unrelated home files to relative links/images.
    libc=C.CDLL(None,use_errno=True)
    def check(n):
        if n<0: raise OSError(C.get_errno(),'Landlock')
        return n
    mask=C.c_uint64(4)
    fd=check(libc.syscall(444,C.byref(mask),8,0))
    for path in ['.',os.environ['XAUTHORITY'],
                 '/usr/lib','/usr/lib64','/etc/ld.so.cache','/dev/null','/dev/urandom','/usr/share/X11']:
        handle=os.open(path,os.O_PATH)
        rule=(C.c_uint64*2)(4,handle)
        check(libc.syscall(445,fd,1,C.byref(rule),0))
        os.close(handle)
    check(libc.prctl(38,1,0,0,0))
    check(libc.syscall(446,fd,0))
    os.close(fd)

def drive(p):
    x=C.CDLL('libX11.so.6')
    xt=C.CDLL('libXtst.so.6')
    x.XOpenDisplay.restype=C.c_void_p
    d=C.c_void_p(x.XOpenDisplay(None))
    if not d: raise RuntimeError('display unavailable')
    try:
        for line in sys.stdin:
            a=line.strip().split()
            if not a or a[0]=='quit': break
            if a[0]=='click':
                xt.XTestFakeMotionEvent(d,0,int(a[1]),int(a[2]),0)
                for press in [1,0]: xt.XTestFakeButtonEvent(d,1,press,0)
            elif a[0]=='key':
                key=x.XKeysymToKeycode(d,x.XStringToKeysym(a[1].encode()))
                if key:
                    for press in [1,0]: xt.XTestFakeKeyEvent(d,key,press,0)
            x.XSync(d,0)
    finally:
        key=x.XKeysymToKeycode(d,x.XStringToKeysym(b'Escape'))
        xt.XTestFakeKeyEvent(d,key,1,0)
        x.XSync(d,0)
        x.XCloseDisplay(d)
        try: p.wait(timeout=3)
        except subprocess.TimeoutExpired: p.kill()

def main():
    exe=root/'vpb9'
    digest=sha(exe.read_bytes())
    if digest!='2cb316f88164c3c7228773fd53827ffe993f4a6b06eafcb8fc8ab1b983fe7cab':
        raise ValueError('wrong engine')
    log('engine',digest)
    payload=exe.read_bytes(); exe=Path.cwd()/'vpb9'; exe.write_bytes(payload); exe.chmod(0o700); assert sha(payload)==digest
    os.environ.update(VPB3_FONT_DIR=str(Path.cwd()/'fonts'),SDL_VIDEODRIVER='x11',SDL_RENDER_DRIVER='software')
    import shutil
    shutil.copytree(root/'fonts','fonts')
    body=fetch()
    page=Path('lonemind.html')
    page.write_bytes(body)
    assert page.read_bytes()==body
    log('engine input',page,sha(page.read_bytes()))
    args=dict(preexec_fn=restrict_reads,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE)
    ref=None
    if '--test' in sys.argv:
        show=subprocess.run([exe,'show',page,'--grab','grab.ppm','--ref','ref.ppm'],check=True,timeout=40,**args)
        log(show.stdout.decode().strip())
        ref=Image.open('ref.ppm').convert('RGB').tobytes()
        assert ref==Image.open('grab.ppm').convert('RGB').tobytes()
        log('Lean reference = SDL readback RGB',sha(ref))
        (root/'last-response.html.txt').write_bytes(body)
    with subprocess.Popen([exe,'run',page,'--timeout','3600000'],**args) as p:
        log('B9 pid',p.pid)
        try:
            for raw in p.stdout:
                line=raw.decode(errors='replace').strip()
                log('VP',line[:240])
                if line.startswith(('READY ','FRAME ')):
                    if line.startswith("READY "): threading.Thread(target=drive,args=(p,),daemon=True).start()
                    im=ImageGrab.grab().convert('RGB')
                    if ref is not None:
                        assert im.tobytes()==ref,'X screen differs'
                        log('X screen = Lean reference',sha(ref))
                        ref=None
                    buf=io.BytesIO()
                    im.save(buf,'PNG')
                    print('PNG '+base64.b64encode(buf.getvalue()).decode(),flush=True)
        finally:
            if p.poll() is None: p.kill()
            log('B9 stopped',p.pid,p.wait(timeout=5))
if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='vp-b9-') as tmp:
        os.chdir(tmp)
        main()
