"""Build and verify the supplementary modules after check_frontier.py.
Use lake env python -B check_remaining.py --base ../frontier-build --out ../supplement-build
with a new output directory. Set LEAN_PATH only to pinned external package directories.
Use --resume only to continue this same build after interruption.
"""
from pathlib import Path
import argparse,os,sys,shutil,subprocess,hashlib,re,csv,json,time
from contextlib import contextmanager

@contextmanager
def serial():
    """Optional shared Windows lock for machines with limited commit space."""
    name=os.environ.get('LEAN_BUILD_MUTEX','')
    if os.name!='nt' or not name:
        yield
        return
    import ctypes
    from ctypes import wintypes as w
    k=ctypes.WinDLL('kernel32',use_last_error=True)
    k.CreateMutexW.argtypes=(ctypes.c_void_p,w.BOOL,w.LPCWSTR)
    k.CreateMutexW.restype=w.HANDLE
    k.WaitForSingleObject.argtypes=(w.HANDLE,w.DWORD)
    k.ReleaseMutex.argtypes=(w.HANDLE,)
    k.CloseHandle.argtypes=(w.HANDLE,)
    lock=k.CreateMutexW(None,False,name)
    ensure(lock and k.WaitForSingleObject(lock,3600000) in (0,128),'Build mutex')
    try:
        # Allow an unrelated high-memory Lean job to finish first.
        for _ in range(180):
            rows=subprocess.check_output(['tasklist','/FI','IMAGENAME eq lean.exe','/FO','CSV','/NH'])
            if b'"lean.exe"' not in rows.lower():break
            time.sleep(3)
        else:raise RuntimeError('Previous Lean process still running')
        yield
    finally:
        k.ReleaseMutex(lock)
        k.CloseHandle(lock)

def execute(cmd,out,env):
    for retry in range(5):
        with serial():
            r=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.returncode==0 or not any(s in r.stdout.lower() for s in (
           b'failed to read file',b'out of memory',b'bad_alloc',b'failed to allocate',b'cannot allocate',b'memory exhausted')):return r
        print('Transient read or allocation failure. Retry',retry+1,flush=True)
        time.sleep(5)
    return r

def ensure(p,msg):
    if not p: raise RuntimeError(msg)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def put(p,s):
    p.write_text(s,encoding='utf8',newline='\n')

def printed_names(cf,m):
    """Resolve local #print axioms names in this fixed source inventory."""
    stack=[]
    names=[]
    lines=cf.old.text(m).splitlines()
    local=None
    for line in lines:
        if line.startswith('namespace '):stack.append(line.split()[1])
        elif line.startswith('end ') and stack and line.split()[1]==stack[-1]:
            stack.pop()
        elif line.startswith('#print axioms '):
            n=line.split()[2]
            if stack:
                n='.'.join(stack+[n])
                if local is None:local=set(cf.old.inventory(m))
                ensure(n in local,'Unresolved local axiom check '+n)
            names.append(n)
    ensure(len(names)==sum(s.startswith('#print axioms') for s in lines),'Unexpected axiom check '+m)
    return names

def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',type=Path,default=Path(__file__).resolve().parent)
    ap.add_argument('--base',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--resume',action='store_true')
    a=ap.parse_args()
    src,base,out=a.source.resolve(),a.base.resolve(),a.out.resolve()
    sys.path.insert(0,str(src))
    import check_frontier as cf
    ensure(cf.HERE==src,'Wrong source directory')
    cf.verify_manifest()
    audit=src.parent/'audit'
    cfg=json.loads((audit/'frontier.json').read_text('utf8'))
    main=cf.plan(cfg['roots'])
    allmods=sorted(p.stem for p in src.glob('*.lean'))
    roots=['Septic','T35Audit','T35BridgeAudit','T35ExtensionAudit','T35OddAudit','T3Audit']
    extras=[m for m in cf.plan(roots) if m not in main]
    ensure(len(main)==471 and len(extras)==45 and set(main+extras)==set(allmods),'Unexpected module set')
    ensure(len(set(m.casefold() for m in allmods))==len(allmods),'Name clash')
    ensure(base!=out and out!=src and base!=src,'Use different directories')
    ensure(a.resume or not out.exists(),'Use a fresh output directory')
    out.mkdir(exist_ok=True,parents=True)
    packages=[Path(p).resolve() for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    paths=[]
    for d in packages:
        if not d.is_dir() or d==src:continue
        ensure(not ({p.stem.casefold() for p in d.glob('*.olean')}&{m.casefold() for m in allmods}),'Project module in external path')
        paths.append(d)
    env=os.environ.copy()
    env['ELAN_TOOLCHAIN']=(src/'lean-toolchain').read_text('utf8').strip()
    env['LEAN_PATH']=os.pathsep.join(map(str,[out,base]+paths))
    version=subprocess.check_output(['lean','--version'],cwd=out,env=env).decode('utf8')
    state=json.loads((base/'state.json').read_text('utf8'))
    ensure(set(state)==set(main),'Unverified base inventory')
    ensure(not {m.casefold() for m in extras}&{p.stem.casefold() for p in base.glob('*.olean')},'Supplements in primary build')
    def fingerprint(m,keys):
        return hashlib.sha256((version+digest(src/(m+'.lean'))+''.join(keys.get(d,'') for d in cf.old.imports(cf.old.text(m)))).encode()).hexdigest()
    keys={}
    def record(w,m,key):
        return [key,digest(w/(m+'.olean')),digest(w/(m+'.log'))]
    for m in main:
        keys[m]=fingerprint(m,keys)
        ensure(state[m]==record(base,m,keys[m]) and digest(base/(m+'.lean'))==digest(src/(m+'.lean')),'Invalid primary artifact '+m)
    print(version.strip(),'primary sources and products checked',len(main),flush=True)
    local=out/'state.json'
    done=json.loads(local.read_text('utf8')) if local.exists() else {}
    build=out/'supplement-build.log'
    if not a.resume:put(build,version.strip()+'\nClean supplementary build, 471 primary dependencies verified.\n')
    def log(s):
        with build.open('a',encoding='utf8',newline='\n') as f:f.write(s+'\n')
        print(s,flush=True)
    for i,m in enumerate(extras,1):
        keys[m]=fingerprint(m,keys)
        source=src/(m+'.lean')
        name=source.name
        if m in done:
            ensure(a.resume and digest(source)==digest(out/name) and done[m]==record(out,m,keys[m]),'Invalid own artifact '+m)
            continue
        print('start',i,m,time.strftime('%H:%M:%S'),flush=True)
        shutil.copyfile(source,out/name)
        result=execute(['lean','-j1','-s65536','-o',m+'.olean',name],out,env)
        (out/(m+'.log')).write_bytes(result.stdout)
        ensure(result.returncode==0 and (out/(m+'.olean')).is_file() and not any(s in result.stdout for s in (b'error:',b'warning:',b'sorryAx')),m+' '+str(result.returncode)+' '+result.stdout.decode('utf8','replace')[:1400])
        done[m]=record(out,m,keys[m])
        tmp=local.with_suffix('.tmp')
        put(tmp,json.dumps(done,sort_keys=True,indent=2)+'\n')
        tmp.replace(local)
        log(f'{i} {len(extras)} built {m}')
    ensure(len(done)==45,'Supplement count')
    with (out/'supplement-build.csv').open('w',encoding='utf8',newline='') as fh:
        w=csv.writer(fh,lineterminator='\n')
        w.writerow(['order','module','replay_group','source_sha256','olean_sha256','build_log_sha256','input_signature'])
        for i,m in enumerate(extras,1):
            sig,obj,lg=done[m]
            w.writerow([i,m,'supplement',digest(src/(m+'.lean')),obj,lg,sig])
    log('All 45 supplementary modules compiled from source.')

if __name__=='__main__':run()
