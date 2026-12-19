"""Build and replay the additional proofs, then display the paper statements.

Use lake env python -B ../audit/check_paper.py --base ../fresh-build --out ../paper-build
after the primary build. Use a new output directory. In the absence of these
arguments, verify the complete reviewed text, statement inventory and recorded evidence.
"""
from pathlib import Path
import argparse, csv, hashlib, json, os, re, shutil, subprocess, sys
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / 'lean'))
import check_frontier as cf

PROOFS = ['PaperGlobal', 'PaperAnalysis', 'PaperImpact', 'PaperRelease', 'RotorAdd']
D = cf.digest
require = cf.ensure


# The arXiv archive keeps the paper above anc/ and renames logs to .txt.
# Logical paths refer to the source tree. Only fixed paths are read.
PAPER_INPUTS = (
    '../main.tex', 'claims.csv', 'Claims.lean', 'Claims.log', 'paper-build.csv',
    'paper-replay.log', 'paper-replay.plan', 'ReplayExpansion.lean', 'check_paper.py',
    '../lean/SHA256SUMS',
) + tuple(m + '.lean' for m in PROOFS)


def review_record(here, paper):
    """Bind the reviewed text, including hypotheses outside result environments,
    to its statement index, proof sources and stored evidence. Normalize LF only.
    """
    lines = []
    for name in PAPER_INPUTS:
        p = paper if name == '../main.tex' else here / name
        if p.suffix == '.log' and not p.is_file():
            p = p.with_suffix('.txt')
        data = p.read_text('utf-8').encode('utf-8')
        lines.append(hashlib.sha256(data).hexdigest() + '  ' + name)
    return '\n'.join(lines) + '\n'


def verify_review(here, paper):
    reviewed = (here / 'paper.sha256').read_text('utf-8')
    current = review_record(here, paper)
    if current != reviewed:
        old = set(reviewed.splitlines())
        changed = [line[66:] for line in current.splitlines() if line not in old]
        require(False, 'Reviewed paper or evidence changed. Recheck the correspondence: '
                + ', '.join(changed or ['paper.sha256']))


def inventory(paper):
    text = paper.read_text('utf-8')
    rows = []
    for m in re.finditer(r'\\begin\{(theorem|lemma|proposition|corollary|remark)\}(.*?)\\end\{\1\}',
                         text, re.S):
        body = m[2]
        key = re.search(r'\\label\{([^}]+)\}', body)[1]
        rows.append((key, m[1], hashlib.sha256(body.encode('utf-8')).hexdigest()))
    return rows


def targets(here, paper):
    verify_review(here, paper)
    with (here / 'claims.csv').open(encoding='utf-8', newline='') as fp:
        rows = list(csv.DictReader(fp))
    expected = inventory(paper)
    require(expected == [(r['key'], r['kind'], r['body_sha256']) for r in rows],
            'LaTeX statement changed, review the correspondence again')
    require(len(rows) == len(set(r['key'] for r in rows)) == 13 and
            sum(r['kind'] != 'remark' for r in rows) == 12, 'statement count')
    names = []
    for row in rows:
        fields = row['lean'].split()
        require(fields and all(n.startswith('Rotor.') for n in fields), row['key'])
        names.extend(n for n in fields if n not in names)
    src = (here / 'Claims.lean').read_text('utf8')
    for directive in ['check', 'print axioms']:
        require(re.findall('^#' + directive + r' (\S+)$', src, re.M) == names, directive)
    require(all(mod in cf.old.imports(src) for mod in PROOFS), 'proof imports')
    return names


def plan(here):
    deps = []
    for mod in PROOFS:
        src = (here / (mod + '.lean')).read_text('utf8')
        require(not cf.old.FORBIDDEN.search(src), mod)
        deps.extend(cf.old.imports(src))
    require(not set(PROOFS) & set(deps), 'proof modules must be independent')
    return sorted(set(deps)) + ['+' + m for m in PROOFS]


def check_logs(folder, names):
    def read(stem):
        f = folder / (stem + '.log')
        return (f if f.exists() else f.with_suffix('.txt')).read_text('utf-8')
    text = read('paper-replay')
    rows = re.findall(r'^kernel replay (\S+) (\d+)$', text, re.M)
    require([r[0] for r in rows] == PROOFS and all(int(r[1]) > 0 for r in rows), 'proof coverage')
    n = sum(int(r[1]) for r in rows)
    require(text.strip().endswith(f'done {len(PROOFS)} modules, {n} entries'), 'replay totals')
    types = read('Claims')
    cf.validate(types, names)
    require(re.findall(r'^module (\S+) (\d+)$', types, re.M) == rows, 'joint proof import')
    constants = [l.split('\t') for l in types.splitlines() if l.startswith('constant\t')]
    require(len(constants) == n, 'declaration inventory')
    for m, k in rows:
        require(sum(1 for r in constants if r[1] == m) == int(k), m)
    for _, m, kind, decl, axioms, safety in constants:
        require(set(filter(None, axioms.split(','))) <= cf.old.ALLOWED, decl)
        require(safety == 'safe' or (safety == 'partial' and kind == 'definition'
                and decl.endswith('._unsafe_rec')), decl)
    require(sum(r[-1] == 'partial' for r in constants) == 1, 'generated helpers')
    print(f'{len(PROOFS)} supplementary proof files, {n} module entries, '
          f'{len(names)} named declarations, 12 result blocks and one remark.')


def build(here, root, base, out, names):
    out.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env['ELAN_TOOLCHAIN'] = (root / 'lean/lean-toolchain').read_text('utf-8').strip()
    deps = [Path(p).resolve() for p in env.get('LEAN_PATH', '').split(os.pathsep) if p]
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out, base] + deps))
    state = json.loads((base / 'state.json').read_text('utf8'))
    for m in cf.plan([x for x in plan(here) if not x.startswith('+')] +
                     [x for x in cf.old.imports((here/'Claims.lean').read_text('utf8')) if x not in PROOFS]):
        require(D(root/'lean'/(m+'.lean')) == D(base/(m+'.lean')) and
                D(base/(m+'.olean')) == state[m][1], m + ' base')
    def run(cmd, name):
        print('Checking', name, flush=True)
        stack = '-s65536' if name in PROOFS else '-s16384'
        r = subprocess.run(['lean', stack, '-j1',*cmd], cwd=out, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out/(name+'.log')).write_bytes(r.stdout)
        require(r.returncode == 0 and all(x not in r.stdout for x in
                (b'warning:', b'error:', b'sorryAx')), r.stdout.decode('utf8','replace')[-1400:])
    for m in PROOFS + ['Claims']:
        shutil.copyfile(here/(m+'.lean'), out/(m+'.lean'))
    for m in PROOFS:
        run(['-o',m+'.olean',m+'.lean'], m)
        require((out/(m+'.olean')).is_file(), m)
    run(['--run',str(here/'ReplayExpansion.lean'),str(here/'paper-replay.plan')], 'paper-replay')
    run(['Claims.lean'], 'Claims')
    check_logs(out, names)
    with (out/'paper-build.csv').open('w', encoding='utf8', newline='') as fp:
        writer = csv.writer(fp, lineterminator='\n')
        writer.writerow(['module','source_sha256','object_sha256','log_sha256'])
        for m in PROOFS:
            writer.writerow([m, D(out/(m+'.lean')), D(out/(m+'.olean')), D(out/(m+'.log'))])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--base',type=Path)
    ap.add_argument('--out',type=Path)
    a = ap.parse_args()
    cf.verify_manifest()
    require(bool(a.base) == bool(a.out), 'pass both --base and --out')
    paper = ROOT/'main.tex'
    if ROOT.name == 'anc' and (ROOT.parent/'main.tex').is_file():
        require(not paper.is_file(), 'Ambiguous paper location in ancillary directory')
        paper = ROOT.parent/'main.tex'
    elif not paper.is_file():
        paper = ROOT.parent/'main.tex'
    names = targets(HERE, paper)
    require(plan(HERE) == (HERE/'paper-replay.plan').read_text('utf8').splitlines(), 'plan')
    if a.base:
        build(HERE, ROOT, a.base.resolve(), a.out.resolve(), names)
    else:
        with (HERE/'paper-build.csv').open(encoding='utf8',newline='') as fp:
            rows = list(csv.DictReader(fp))
        require([r['module'] for r in rows] == PROOFS, 'proof inventory')
        for r in rows:
            require(D(HERE/(r['module']+'.lean')) == r['source_sha256'], r['module'])
        check_logs(HERE, names)


if __name__ == '__main__':
    main()
