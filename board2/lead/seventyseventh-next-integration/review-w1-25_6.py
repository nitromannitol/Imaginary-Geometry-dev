"""Archive W1's independently reviewed exact 25.6 successful subset."""
from pathlib import Path
import csv
import hashlib
import re
import subprocess as sp

board = Path(__file__).resolve().parent
team = board.parent.parent
repo = Path.cwd().parent.parent / 'sol1' / 'lean'
commits = [
    '3d78c873eba71186b75f6ce4aed6c3ad20bed124',
    '4c97c810c59a6067ba0e9f78be1dc0fe5c5bb362',
]
approved = team / 'w1' / 'downstream-25'
run = team / 'w1' / 'queue-25-0530'
results = run / 'results'
built = results / 'VerifiedSubset.log'
actual = results / 'ActualGroup.log'
build_text = built.read_text()
actual_text = actual.read_text()
assert 'Build completed successfully (21839 jobs).' in build_text
assert 'error: build failed' in actual_text
status = dict(line.split('\t') for line in (results / 'status.tsv').read_text().splitlines())
assert status['ActualGroup'] == 'FAIL' and status['VerifiedSubset'] == 'PASS'
assert all(v == 'PASS' for k, v in status.items() if k.startswith('Audit-'))
hashes = {
    parts[1]: parts[0] for line in (run / 'hashes.txt').read_text().splitlines()
    if (parts := line.split())
}
hash_log = (results / 'hashes.log').read_text()
probe_re = re.compile(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
decl_re = re.compile(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)')
standard = {'propext', 'Classical.choice', 'Quot.sound'}

def git(*args, tree=repo):
    return sp.check_output(['git', '-C', str(tree), *args], text=True).strip()

def blob(*args):
    return sp.check_output(['git', '-C', str(repo), *args])

tip = git('ls-remote', 'github', 'refs/heads/team/w1', tree=Path.cwd()).split()[0]
for sha in commits:
    sp.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor', sha, tip], check=True)
assert git('rev-parse', commits[1] + '^') == commits[0]
assert git('rev-parse', commits[0] + '^') == '0a36671f226428153ad785e1c058629f6c4e484c'
owner_proposals = ('around-extraction', 'opening-base-extraction', 'calibration-extraction', 'cap-jordan-extraction')
old_owner_probe = {
    'N28_3BoundaryAtlas': 'N29_1OpeningBase',
    'N29_1OpeningBank': 'N29_1OpeningMeanBase',
    'N29_1OpeningCalibratedMean': 'N29_1OpeningMeanBase',
    'N29_1OpeningClearance': 'N29_1OpeningBase',
    'N29_1OpeningDiskChart': 'N29_1OpeningBase',
    'N29_1OpeningGap': 'N29_1OpeningMeanBase',
    'N29_1Secants': 'N29_1TurnConstant',
    'PlaneAlignment': 'N29_1OpeningBase',
}
rows_c, rows_b, rows_p, rows_e, comparisons = [], [], [], [], []
patches = []
for sha in commits:
    check = sp.run(['git', '-C', str(repo), 'diff', '--check', sha+'^', sha], capture_output=True, text=True)
    assert check.returncode == 0, check.stdout
    paths = git('diff-tree', '--no-commit-id', '--name-only', '-r', sha).splitlines()
    assert len(paths) == (14 if sha == commits[0] else 6)
    rows_c.append(('w1', sha, len(paths), 0))
    patches.append((sha, blob('show', '--binary', '--format=fuller', sha)))
    for path in paths:
        assert path.startswith('IGBlueprint/Lib/') and path.endswith('.lean')
        data = blob('show', f'{sha}:{path}')
        digest = hashlib.sha256(data).hexdigest()
        assert digest == hashes[path] and path + ': OK' in hash_log, path
        module = path[:-5].replace('/', '.')
        stem = Path(path).stem
        assert re.search(r'(?:Built|Replayed) '+re.escape(module)+r'\b', actual_text), path
        # The managed subset script selects the successful named targets
        # from ActualGroup; Lake can omit already-current quiet modules.
        assert stem in (run/'modules.txt').read_text().splitlines(), path
        assert not re.search(r'(?m)^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit)\s*$', data.decode()), path
        if Path(path).exists():
            before = git('rev-parse', f'{sha}^:{path}')
            assert before == git('rev-parse', f'HEAD:{path}', tree=Path.cwd()), path
        else:
            before = '0' * 40
            assert git('diff-tree', '--no-commit-id', '--diff-filter=A', '--name-only', '-r', sha, '--', path) == path
        after = git('rev-parse', f'{sha}:{path}')
        rows_b.append((sha, path, before, after))
        if sha == commits[0]:
            matches = [f for name in owner_proposals for f in (approved/name).glob(Path(path).name) if f.read_bytes() == data]
            assert len(matches) == 1, path
            comparisons.append(f'{path}\t{digest}\t{matches[0].relative_to(team)}')
        probe = results / f'Audit-{old_owner_probe.get(stem,stem)}.log'
        records = probe_re.findall(probe.read_text())
        assert records and all(set(x.strip() for x in ax.split(',') if x.strip()) <= standard for _, ax in records), path
        if stem in old_owner_probe:
            # The unchanged retained declarations were independently checked
            # during relocation review. The changed owner was replayed and
            # its exact moved declarations are audited in the new owner.
            names = []
        else:
            names = [d for d,_ in records]
            declarations = decl_re.findall(data.decode())
            assert len(names) == len(declarations) and all(any(d.endswith('.'+n) for d in names) for n in declarations)
        rows_p.extend(('w1',module,d) for d in names)
        rows_e.append(('w1',sha,path,str(built),str(probe),len(names)))
assert len(rows_p) == 44 and len({d for _,_,d in rows_p}) == 44

def append(name, rows, key):
    f = board / name
    with f.open() as src:
        reader = csv.reader(src, delimiter='\t')
        header = next(reader)
        old = list(reader)
    keys = {key(r) for r in rows}
    old = [r for r in old if key(r) not in keys]
    with f.open('w') as dst:
        writer = csv.writer(dst, delimiter='\t', lineterminator='\n')
        writer.writerow(header)
        writer.writerows(old)
        writer.writerows(rows)

for sha, patch in patches:
    (board / 'patches' / f'w1-{sha}.patch').write_bytes(patch)
append('review-candidate-commits.tsv', rows_c, lambda r: r[1])
append('review-virtual-blobs.tsv', rows_b, lambda r: (r[0],r[1]))
append('all-worker-public-declarations.tsv', rows_p, lambda r: r[2])
append('worker-build-evidence.tsv', rows_e, lambda r: (r[1],r[2]))
audit_path = board/'Axioms-w1.lean'
lines = audit_path.read_text().splitlines()
imports = list(dict.fromkeys([l for l in lines if l.startswith('import ')] + ['import '+m for _,m,_ in rows_p]))
probe_lines = list(dict.fromkeys([l for l in lines if l.startswith('#print axioms ')] + ['#print axioms '+d for _,_,d in rows_p]))
audit_path.write_text('\n'.join(imports + [''] + probe_lines) + '\n')
(board/'w1-25_6-relocation-review.tsv').write_text('path\tsha256\texact_approved_board_source\n'+'\n'.join(comparisons)+'\n')
print('W1 exact subset accepted for staging:',len(rows_c),'commits,',len(rows_b),'paths,',len(rows_p),'actual imported standard-only declarations; 14 approved proposal sources byte-identical.')
