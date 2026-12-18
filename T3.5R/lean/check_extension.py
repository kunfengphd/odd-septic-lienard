"""Rebuild this extension and local dependencies in an empty folder.
Run with lake env python check_extension.py after obtaining the Mathlib cache."""
import os, re, sys, tempfile, subprocess, shutil, hashlib
from pathlib import Path

BASE = Path(__file__).resolve().parent
AUDIT = 'T35ExtensionAudit'
ALLOWED = {'propext','Quot.sound','Classical.choice'}
FORBIDDEN = re.compile(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|native_decide)\b')
def check(ok, why):
    if not ok:
        raise RuntimeError(why)
def text(mod):
    return (BASE / (mod+'.lean')).read_text(encoding='utf-8-sig')
def imports(src):
    return re.findall(r'^(?:public )?import (?:all )?([\w.]+)\s*$', src, re.M)
def inventory(mod):
    names=[]
    ns=[]
    for line in text(mod).splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end ') and ns and line.split()[1] == ns[-1]:
            ns.pop()
        m = re.match(r'^(?:@\[[^\]]+\]\s+)?(?:(?:noncomputable|protected|public)\s+)*(?:theorem|lemma)\s+([^\s(:{]+)',line)
        if m:
            names.append('.'.join(ns+[m[1]]))
    return names
def validate(log, expected):
    check('warning:' not in log.lower() and 'sorryAx' not in log and 'error:' not in log.lower(),log[:2000])
    rows = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    check([k for k,_ in rows]==expected and len(set(expected))==len(expected), 'Mismatched audit inventory')
    for k,v in rows:
        deps={d.strip() for d in v.split(',') if d.strip()}
        check(deps <= ALLOWED, (k,deps))
    return len(rows)
def plan():
    mods=imports(text(AUDIT))
    names=[n for m in mods for n in inventory(m)]
    check(names and names==re.findall(r'^#print axioms (\S+)', text(AUDIT),re.M), 'Recompute audit inventory')
    order=[]
    def visit(m):
        if m in order:
            return
        s=text(m)
        check(not FORBIDDEN.search(s), 'Forbidden token in '+m)
        for dep in imports(s):
            if (BASE/(dep+'.lean')).exists():
                visit(dep)
        order.append(m)
    visit(AUDIT)
    return order, names
def run(cmd,tmp,env):
    p=subprocess.run(cmd,cwd=tmp,env=env,capture_output=True)
    msg=(p.stdout+p.stderr).decode('utf8','replace')
    check(p.returncode==0 and 'warning:' not in msg.lower() and 'sorryAx' not in msg, msg)
    return msg
def main():
    order,names=plan()
    with tempfile.TemporaryDirectory(prefix='T35R_extension_') as work:
        tmp=Path(work)
        env=os.environ.copy()
        env['ELAN_TOOLCHAIN']=(BASE/'lean-toolchain').read_text(encoding='utf8').strip()
        paths=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
        env['LEAN_PATH']=os.pathsep.join([str(tmp)]+paths)
        print(run(['lean','--version'],tmp,env),flush=True)
        run([sys.executable,'-B',str(BASE/'gen_chains.py'),'--output',str(tmp/'chains.txt')],tmp,env)
        check((tmp/'chains.txt').read_text(encoding='utf8')==text('Chains'),'Rebuilt tables differ')
        for m in order:
            name=m+'.lean'
            shutil.copyfile(BASE/name,tmp/name)
            log=run(['lean','-j1','-o',m+'.olean',name],tmp,env)
            print('OK',m,flush=True)
        print(log,flush=True)
        print('Checked declarations',validate(log,names),flush=True)
if __name__=='__main__':
    main()
