"""Run after check_frontier.py --theory using the same --build directory.
Invoke inside lake env so that the pinned Mathlib package is on LEAN_PATH.
"""
from pathlib import Path
import argparse,os,subprocess,sys,tempfile,shutil
from check_frontier import verify_manifest, digest, HERE, ROOT, ensure

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--build',type=Path,default=ROOT/'frontier-build')
    ap.add_argument('--generators-only',action='store_true')
    args=ap.parse_args()
    verify_manifest()
    with tempfile.TemporaryDirectory() as t:
        for item in ['WLeadDriftGenerate.py','WLeadPolarGenerate.py']:
            shutil.copy2(HERE/item,t)
            subprocess.run([sys.executable,'-B',item],cwd=t,check=True)
        for m in ['WLeadDrift','WLeadDriftFive','WLeadCompactLaw','WLeadPolar']:
            ensure(digest(HERE/(m+'.lean'))==digest(Path(t)/(m+'.lean')),m)
    print('Drift and polar coefficient regeneration passed.',flush=True)
    if args.generators_only:return
    work=args.build.resolve()
    path=ROOT/'audit'/'fullreplay.plan'
    mods=[s[1:] for s in path.read_text('utf8').splitlines() if s.startswith('+')]
    for m in mods:
        ensure((work/(m+'.olean')).is_file(),'Build the theory modules first: '+m)
        ensure(digest(work/(m+'.lean'))==digest(HERE/(m+'.lean')),m)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(work)]+[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
    r=subprocess.run(['lean','-s65536','-j1','--run',str(ROOT/'audit'/'ReplayExpansion.lean'),str(path)],env=env,cwd=work,check=True,capture_output=True)
    log=r.stdout.decode('utf8')
    rows=[s.split()[2] for s in log.splitlines() if s.startswith('kernel replay ')]
    ensure(rows==mods and 'done '+str(len(mods))+' modules' in log,'Unexpected replay result')
    (work/'expansion-replay.log').write_bytes(r.stdout)
    print(log.splitlines()[-1])
if __name__=='__main__':main()
