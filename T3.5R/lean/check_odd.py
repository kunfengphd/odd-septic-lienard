"""Rebuild the odd-orbit proof in an empty directory with Mathlib on LEAN_PATH.
From this directory run lake env python -B check_odd.py. Python 3.10 or newer."""
import hashlib, os, re, shutil, sys, tempfile
from pathlib import Path
import check_extension as ck

ck.AUDIT = 'T35OddAudit'

def inventory():
    mods = ck.imports(ck.text(ck.AUDIT))
    sources = {p.stem for p in ck.BASE.glob('Odd*.lean')} - {'OddJet'}
    ck.check(set(mods) == sources and len(mods) == len(sources), 'Incomplete module inventory')
    order, names = ck.plan()
    ck.check(all(d.startswith('Mathlib.') or d in order for m in order
                 for d in ck.imports(ck.text(m))), 'Missing project source')
    ck.check('Rotor.OddOrbit.main' in names, 'No final theorem')
    return order, names

def check_hashes():
    for line in (ck.BASE/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ',1)
        ck.check(digest == hashlib.sha256((ck.BASE/name).read_bytes()).hexdigest(), name)

def main():
    check_hashes()
    order, names = inventory()
    with tempfile.TemporaryDirectory(prefix='odd_orbit_') as work:
        tmp = Path(work)
        env = os.environ.copy()
        env['ELAN_TOOLCHAIN'] = (ck.BASE/'lean-toolchain').read_text(encoding='utf8').strip()
        paths = [Path(p).resolve() for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
        excluded = {ck.BASE,ck.BASE/'.lake/build/lib/lean'}
        env['LEAN_PATH'] = os.pathsep.join([str(tmp)]+[str(p) for p in paths if p not in excluded])
        print(ck.run(['lean','--version'],tmp,env),flush=True)
        for m in order:
            src = m+'.lean'
            shutil.copyfile(ck.BASE/src,tmp/src)
            log = ck.run(['lean','-j1','-o',m+'.olean',src],tmp,env)
            print('OK',m,flush=True)
        print(log,flush=True)
        print('Source modules including audit',len(order))
        print('Checked theorem and lemma declarations',ck.validate(log,names),flush=True)

if __name__=='__main__':
    main()
