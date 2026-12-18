"""Rebuild the published proof modules in a separate directory.

In lean/, after obtaining the pinned Mathlib cache:
    lake env python -B check_frontier.py --theory
    lake env python -B check_frontier.py
The default checks every module in the new proof closures, including the
packed tables in this snapshot. For an independent empty rebuild specify
a new --build path. The incremental cache is for your own builds only.
"""
from pathlib import Path
import sys,os,argparse,hashlib,json,subprocess,re,shutil
import check_extension as old

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ensure(h,msg):
    if not h: raise RuntimeError(msg)
def inventory(audit):
    return [k for m in old.imports(old.text(audit)) for k in old.inventory(m)]
def validate(log,names):
    ensure(not any(t in log for t in ('warning:', 'error:', 'sorryAx')), log[:500])
    rows=re.findall(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
    ensure([k for k,_ in rows]==names and len(set(names))==len(names),'Inventory mismatch')
    for k,v in rows:
        ax={i.strip() for i in v.split(',') if i.strip()}
        ensure(ax<=old.ALLOWED,(k,ax))
    return rows
def plan(roots):
    out=[]
    def visit(m):
        if m in out:return
        if m.split('.')[0] in ('Init','Mathlib','Std','Lean'):return
        src=old.text(m)
        ensure(not old.FORBIDDEN.search(src),'Forbidden token '+m)
        for child in old.imports(src):visit(child)
        out.append(m)
    for m in roots:visit(m)
    return out
def verify_manifest():
    for row in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        k,n=row.split('  ',1)
        ensure(digest(ROOT/n)==k,n)
def run(args):
    verify_manifest()
    info=json.loads((ROOT/'audit'/'frontier.json').read_text('utf8'))
    targets=info['theory'] if args.theory else info['roots']
    order=plan(targets)
    print('Hash check passed. Local modules',len(order),flush=True)
    if args.manifest_only:return
    work=args.build.resolve()
    ensure(work!=HERE,'Separate --build required')
    work.mkdir(exist_ok=True,parents=True)
    state=work/'state.json'
    saved=json.loads(state.read_text('utf8')) if state.exists() else {}
    env=os.environ.copy()
    env['ELAN_TOOLCHAIN']=(HERE/'lean-toolchain').read_text(encoding='utf8').strip()
    env['LEAN_PATH']=os.pathsep.join([str(work)]+[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
    version=subprocess.check_output(['lean','--version'],env=env,cwd=work).decode('utf8')
    print(version,flush=True)
    signatures={}
    for i,m in enumerate(order,1):
        src=HERE/(m+'.lean');obj=work/(m+'.olean');log=work/(m+'.log')
        deps=''.join(signatures.get(d,'') for d in old.imports(old.text(m)))
        key=hashlib.sha256((version+digest(src)+deps).encode()).hexdigest()
        signatures[m]=key
        hit=obj.is_file() and log.is_file() and saved.get(m)==[key,digest(obj),digest(log)]
        if not hit:
            shutil.copyfile(src,work/src.name)
            r=subprocess.run(['lean','-j1','-s65536','-o',obj.name,src.name],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log.write_bytes(r.stdout)
            ensure(r.returncode==0 and obj.is_file() and not any(k in r.stdout for k in (b'warning:',b'sorryAx',b'error:')),r.stdout.decode('utf8','replace')[:1200])
            saved[m]=[key,digest(obj),digest(log)]
            tmp=state.with_suffix('.tmp')
            tmp.write_text(json.dumps(saved,sort_keys=True,indent=2),encoding='utf8')
            tmp.replace(state)
        print(i,len(order),'cached' if hit else 'built',m,flush=True)
    for m in targets:
        names=re.findall(r'^#print axioms (\S+)',old.text(m),re.M)
        if names:
            print(m, len(validate((work/(m+'.log')).read_text('utf8'),names)), 'declarations checked')
    print('Verified scope', 'theory' if args.theory else info['scope'])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build',type=Path,default=ROOT/'frontier-build')
    p.add_argument('--theory',action='store_true')
    p.add_argument('--manifest-only',action='store_true')
    run(p.parse_args())
