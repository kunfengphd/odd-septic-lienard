"""Run after check_frontier.py --theory using the same --build directory.
Invoke inside lake env so that the pinned Mathlib package is on LEAN_PATH.
"""
from pathlib import Path
import argparse,json,os,subprocess,sys,tempfile,shutil
from check_frontier import verify_manifest, digest, HERE, ROOT, ensure, plan

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--build',type=Path,default=ROOT/'frontier-build')
    ap.add_argument('--generators-only',action='store_true')
    ap.add_argument('--closure',action='store_true',
        help='After a full build, replay the additional analytical and rotor modules.')
    ap.add_argument('--all',action='store_true',
        help='After the full build, replay all modules reached from the published roots.')
    args=ap.parse_args()
    verify_manifest()
    with tempfile.TemporaryDirectory() as t:
        for item in ['WLeadDriftGenerate.py','WLeadPolarGenerate.py','NonicExtraGenerate.py']:
            shutil.copy2(HERE/item,t)
            subprocess.run([sys.executable,'-B',item],cwd=t,check=True)
        for m in ['WLeadDrift','WLeadDriftFive','WLeadCompactLaw','WLeadPolar','NonicExtraLaw']:
            ensure(digest(HERE/(m+'.lean'))==digest(Path(t)/(m+'.lean')),m)
    print('Drift, polar and degree-nine coefficient regeneration passed.',flush=True)
    labels=['base-analytic','base-numbers','base-jets','base-paths','base-mechanics',
            'closure-theory','closure-rotor']
    covered=set()
    for label in labels:
        rows=(ROOT/'audit'/(label+'.plan')).read_text('utf8').splitlines()
        for line in rows:
            if line.startswith('+'):
                ensure(line[1:] not in covered,'Duplicate module '+line)
                covered.add(line[1:])
            else:
                ensure(line.split('.')[0] in ('Init','Std','Lean','Mathlib') or line in covered,
                       'Unverified local dependency '+line)
    roots=json.loads((ROOT/'audit'/'frontier.json').read_text('utf8'))['roots']
    ensure(covered==set(plan(roots)),'Replay inventory does not match the build.')
    print('Replay inventory:',len(covered),'modules.',flush=True)
    if args.generators_only:return
    work=args.build.resolve()
    if args.all or args.closure:
        for label in (labels if args.all else labels[-2:]):
            replay(work,label,label)
    else:
        for label in ['base-analytic','closure-theory']:
            replay(work,label,label)
def replay(work,plan,label):
    path=ROOT/'audit'/(plan+'.plan')
    mods=[s[1:] for s in path.read_text('utf8').splitlines() if s.startswith('+')]
    for m in mods:
        ensure((work/(m+'.olean')).is_file(),'Build the required modules first: '+m)
        ensure(digest(work/(m+'.lean'))==digest(HERE/(m+'.lean')),m)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(work)]+[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
    r=subprocess.run(['lean','-s65536','-j1','--run',str(ROOT/'audit'/'ReplayExpansion.lean'),str(path)],env=env,cwd=work,check=True,capture_output=True)
    log=r.stdout.decode('utf8')
    rows=[s.split()[2] for s in log.splitlines() if s.startswith('kernel replay ')]
    ensure(rows==mods and 'done '+str(len(mods))+' modules' in log,'Unexpected replay result')
    (work/(label+'-replay.log')).write_bytes(r.stdout)
    print(label,log.splitlines()[-1],flush=True)
if __name__=='__main__':main()
