"""Cross-check the published records. Use the Lean build for proof checking."""
from pathlib import Path
import csv
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / 'lean'))
import check_frontier as checker


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def table(name):
    with (HERE / name).open(encoding='utf-8', newline='') as file:
        return list(csv.DictReader(file))


def log(name):
    path = HERE / (name + '.log')
    if not path.exists():
        path = path.with_suffix('.txt')
    return path.read_text(encoding='utf-8')


def main():
    checker.verify_manifest()
    cfg = json.loads((HERE / 'frontier.json').read_text(encoding='utf-8'))
    fresh = cfg['fresh_build']
    targets = set(checker.plan(cfg['roots']))
    require(len(targets) == cfg['local_dependency_closure'] == 471, 'dependency graph')
    require(fresh['modules'] == fresh['built'] == len(targets) and fresh['cached'] == 0,
            'recorded build sizes')
    signatures = {}
    groups = {}
    objects = {}
    records = table('build.csv')
    raw = log('build')
    require('Empty directory: True' in raw and ' cached ' not in raw, 'empty build record')
    require(fresh['toolchain'] in raw, 'toolchain record')
    require(fresh['mathlib'] in (ROOT / 'lean/lakefile.toml').read_text('utf-8'), 'Mathlib pin')
    built = re.findall(r'^(\d+) (\d+) built (\S+)$', raw, re.M)
    require(len(built) == len(records) == len(targets), 'build log')
    for i, row in enumerate(records, 1):
        m = row['module']
        require(m in targets and m not in signatures, m)
        require(row['order'] == str(i) and built[i-1] == (str(i), str(len(targets)), m), m)
        source = checker.digest(ROOT / 'lean' / (m + '.lean'))
        require(source == row['source_sha256'], m + ' source digest')
        children = checker.old.imports(checker.old.text(m))
        inputs = ''.join(signatures[child] for child in children if child in targets)
        variants = (fresh['toolchain'] + nl + source + inputs for nl in ['\n', '\r\n'])
        require(row['input_signature'] in {hashlib.sha256(v.encode()).hexdigest()
                                           for v in variants}, m + ' signature')
        signatures[m] = row['input_signature']
        groups[m] = row['replay_group']
        objects[m] = (source, row['olean_sha256'])
    covered = set()
    total = 0
    for name, expected in cfg['kernel_replay'].items():
        order = (HERE / (name + '.plan')).read_text('utf-8').splitlines()
        mods = [v[1:] for v in order if v.startswith('+')]
        data = log(name)
        entries = re.findall(r'^kernel replay (\S+) (\d+)$', data, re.M)
        require([v for v, _ in entries] == mods, name + ' replay order')
        count = sum(int(n) for _, n in entries)
        require(data.strip().endswith(f'done {len(mods)} modules, {count} entries'), name)
        require(expected == {'modules': len(mods), 'entries': count}, name + ' totals')
        for m in mods:
            require(groups[m] == name and m not in covered, m + ' replay group')
            covered.add(m)
        total += count
    require(covered == targets, 'replay coverage')
    paths = {f'CertPath{i:02d}' for i in range(1, 77)}
    require(paths == {m for m in groups if groups[m] == 'base-paths'}, 'Taylor paths')
    seen = set()
    for row in table('path-objects.csv'):
        m = row['module']
        require(m not in seen and row['role'] == ('path' if m in paths else 'dependency'), m)
        require(objects[m] == (row['source_sha256'], row['fresh_olean_sha256']), m)
        require(row['fresh_olean_sha256'] == row['replay_olean_sha256'], m + ' identity')
        seen.add(m)
    require(seen == set(checker.plan(sorted(paths))), 'path dependencies')
    names = re.findall(r'^#print axioms (\S+)', (HERE / 'Paper.lean').read_text('utf-8'), re.M)
    checker.validate(log('Paper'), names)
    require(len(names) == fresh['paper_declarations'] == 20, 'paper inventory')
    axioms = table('axioms.csv')
    require(len(axioms) == len({v['declaration'] for v in axioms})
            == fresh['distinct_root_declarations'], 'axiom inventory')
    for row in axioms:
        deps = {d.strip() for d in row['axioms'].split(',') if d.strip()}
        require(deps <= checker.old.ALLOWED, row['declaration'])
    print(f'Records agree for {len(targets)} modules, {total} kernel entries, '
          f'{len(paths)} Taylor paths and {len(names)} principal declarations.')


if __name__ == '__main__':
    main()
