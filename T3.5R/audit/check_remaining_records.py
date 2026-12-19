"""Cross-check supplementary records against the source, the primary build
records, and each other. Run the Lean builds and replay for proof checking.
"""
import argparse
import collections
import csv
import hashlib
import json
import re
import sys
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def table(path):
    with path.open(encoding='utf8', newline='') as file:
        return list(csv.DictReader(file))


def log(directory, name):
    path = directory / (name + '.log')
    if not path.is_file():
        path = path.with_suffix('.txt')
    return path.read_text('utf8')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--primary', type=Path)
    parser.add_argument('--records', type=Path)
    options = parser.parse_args()
    root = options.root.resolve()
    primary = options.primary or root / 'audit'
    records = options.records or root / 'audit'
    src = root / 'lean'
    sys.path.insert(0, str(src))
    import check_frontier as cf
    from check_remaining import printed_names
    cf.verify_manifest()
    cfg = json.loads((root / 'audit/frontier.json').read_text('utf8'))
    summary = json.loads((records / 'supplement.json').read_text('utf8'))
    main = cf.plan(cfg['roots'])
    roots = ['Septic', 'T35Audit', 'T35BridgeAudit', 'T35ExtensionAudit', 'T35OddAudit', 'T3Audit']
    extra = [m for m in cf.plan(roots) if m not in main]
    modules = main + extra
    require(len(main) == 471 and len(extra) == 45 and len(set(modules)) == 516, 'module count')
    require(set(modules) == {p.stem for p in src.glob('*.lean')}, 'module coverage')
    require(summary['modules'] == summary['built'] == 45 and summary['cached'] == 0, 'fresh build')
    version = summary['toolchain']
    build = log(records, 'supplement-build')
    require(version in build and ' cached ' not in build, 'supplement build log')
    require(re.findall(r'^(\d+) 45 built (\S+)$', build, re.M)
            == [(str(i), m) for i, m in enumerate(extra, 1)], 'build order')
    imports = {m: cf.old.imports(cf.old.text(m)) for m in modules}
    signatures = {}
    objects = {}
    groups = {}
    for directory, file, order in ((primary, 'build.csv', main),
                                   (records, 'supplement-build.csv', extra)):
        rows = table(directory / file)
        actual = [r['module'] for r in rows]
        require(len(actual) == len(order) and set(actual) == set(order), file)
        if file == 'supplement-build.csv':
            require(actual == extra, 'supplementary build order')
        for i, row in enumerate(rows, 1):
            m = row['module']
            require(int(row['order']) == i, 'record order ' + m)
            src_hash = cf.digest(src / (m + '.lean'))
            require(row['source_sha256'] == src_hash, 'source ' + m)
            require(all(c not in modules or c in signatures for c in imports[m]),
                    'non-topological order at ' + m)
            deps = ''.join(signatures[c] for c in imports[m] if c in modules)
            valid = {hashlib.sha256((version + nl + src_hash + deps).encode()).hexdigest()
                     for nl in ('\n', '\r\n')}
            require(row['input_signature'] in valid, 'signature ' + m)
            signatures[m] = row['input_signature']
            objects[m] = row['olean_sha256']
            groups[m] = row['replay_group']
    artifacts = table(records / 'all-objects.csv')
    files = set()
    for row in artifacts:
        m, f = row['module'], row['file']
        require(m in objects and f not in files and int(row['bytes']) > 0, f)
        require(re.fullmatch('[a-f0-9]{64}', row['sha256']), 'hash ' + f)
        if f == m + '.olean':
            require(row['sha256'] == objects[m], 'object ' + m)
        files.add(f)
    expected = {m + '.olean' for m in modules}
    for m in modules:
        if re.search(r'^module\s*$', cf.old.text(m), re.M):
            expected.update(m + e for e in ('.olean.server', '.olean.private', '.ir', '.ir.sig'))
    require(files == expected and len(files) == summary['artifact_hashes'], 'object coverage')

    direct = sorted({c for m in extra for c in imports[m] if c not in extra})
    require(not set(cf.plan(direct)) & set(extra), 'replay base')
    plan = (records / 'supplement.plan').read_text('utf8').splitlines()
    require(plan == direct + ['+' + m for m in extra], 'supplementary replay plan')
    totals = {}
    for group in sorted(set(groups.values())):
        directory = records if group == 'supplement' else primary
        content = log(directory, group)
        rows = re.findall(r'^kernel replay (\S+) (\d+)$', content, re.M)
        count = sum(int(n) for m, n in rows)
        require(content.strip().endswith(f'done {len(rows)} modules, {count} entries'), group)
        if group == 'supplement':
            require([m for m, n in rows] == extra and count == summary['replay_entries'], group)
        for m, n in rows:
            require(groups[m] == group and m not in totals, 'replay ' + m)
            totals[m] = int(n)
    require(set(totals) == set(modules), 'incomplete replay')
    require(sum(totals.values()) == summary['joint_import_entries'], 'entry total')
    rows = table(records / 'all-constants.csv')
    require(table(records / 'supplement-constants.csv') == [r for r in rows if r['module'] in extra],
            'supplementary declarations')
    require(collections.Counter(r['module'] for r in rows) == collections.Counter(totals),
            'entry counts by module')
    require(dict(collections.Counter(r['safety'] for r in rows)) == summary['joint_import_safety'],
            'declaration safety')
    require(dict(collections.Counter(r['kind'] for r in rows)) == summary['joint_import_entry_kinds'],
            'declaration kinds')
    declared = {}
    theorems = set()
    for row in rows:
        name = row['declaration']
        axioms = row['axioms']
        require(axioms == declared.setdefault(name, axioms), 'conflicting declarations ' + name)
        require({a for a in axioms.split(', ') if a} <= cf.old.ALLOWED, 'dependencies ' + name)
        if row['kind'] == 'theorem':
            require(row['safety'] == 'safe', name)
            theorems.add((row['module'], name))
    require(len(declared) == summary['joint_import_distinct_names'], 'declaration count')
    public = {(m, n) for m in modules for n in cf.old.inventory(m)}
    require(public <= theorems and len(public) == summary['source_inventory_public_theorems_all'],
            'source inventory')
    for filename, selected, checked, distinct in (
            ('supplement-axioms.csv', extra, 'named_axiom_checks', 'distinct_named_checks'),
            ('all-axioms.csv', modules, 'all_primary_and_supplementary_checks', 'distinct_combined_named_checks')):
        inventory = collections.defaultdict(list)
        for m in selected:
            for name in printed_names(cf, m):
                inventory[name].append(m)
        require(len(inventory) == summary[distinct], filename)
        require(sum(map(len, inventory.values())) == summary[checked], filename)
        expected_rows = [dict(declaration=k, axioms=declared[k], audit_modules=', '.join(inventory[k]))
                         for k in sorted(inventory)]
        require(table(records / filename) == expected_rows, filename)
    require({n for m, n in public} <= inventory.keys(), 'unprinted public theorem')
    print('Supplementary records agree for', len(extra), 'modules.')
    print('Combined records cover', len(modules), 'modules,', len(rows),
          'declaration entries and', len(inventory), 'distinct named checks.')


if __name__ == '__main__':
    main()
