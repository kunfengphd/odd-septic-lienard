"""Run under lake env python check_new.py. Always compile in an empty directory."""
from pathlib import Path
import subprocess, tempfile, os, sys, re
root=Path(__file__).resolve().parent
modules='Access Shape Boundary Budget Excursion Chains LimitSet Skew T35Audit'.split()
def require(ok,what):
    if not ok: raise RuntimeError(what)
def run(args,cwd,env):
    p=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    s=p.stdout.decode('utf-8','replace')
    require(p.returncode==0 and 'warning:' not in s.lower() and 'sorryAx' not in s,s)
    return s
with tempfile.TemporaryDirectory(prefix='T35R_') as temp:
    t=Path(temp)
    env=os.environ.copy()
    env['ELAN_TOOLCHAIN']=(root/'lean-toolchain').read_text(encoding='utf8').strip()
    paths=[str(Path(d).resolve()) for d in env.get('LEAN_PATH','').split(os.pathsep) if d]
    env['LEAN_PATH']=os.pathsep.join([str(t)]+paths)
    print('Compiler',run(['lean','--version'],t,env).strip(),flush=True)
    run([sys.executable,'-B',str(root/'gen_chains.py'),'--output',str(t/'fresh')],t,env)
    require((root/'Chains.lean').read_text('utf8')==(t/'fresh').read_text('utf8'),'chains mismatch')
    print('Chains regenerated from 152 arc records.',flush=True)
    for mod in modules:
        name=mod+'.lean'
        src=(root/name).read_text(encoding='utf8')
        require(not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|native_decide)\b',src),name)
        (t/name).write_text(src,encoding='utf8')
        log=run(['lean','-j1','-o',mod+'.olean',name],t,env)
        print(name,'OK',flush=True)
    wanted=re.findall(r'^#print axioms (\S+)',src,re.M)
    hits=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
    require([key for key,deps in hits]==wanted and len(set(wanted))==len(wanted),log)
    for key,deps in hits:
        require(set(deps.replace('\n','').replace(' ','').split(','))<={'','propext','Quot.sound','Classical.choice'},key)
    print(log.strip())
    print('Audited',len(hits),'new declarations.')

