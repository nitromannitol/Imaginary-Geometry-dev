from pathlib import Path
import csv
import hashlib
import re
import subprocess as sp

board = Path(__file__).resolve().parent
tree = Path.cwd()
root = tree.parent.parent
zero = '0' * 40
workers = {'w1': 'sol1', 'w2': 'sol2', 'w3': 'sol3', 'c1': 'claude1', 'c2': 'claude2', 'n1': 'neon1'}

def git(*args):
    return sp.check_output(['git', *args], text=True).strip()

assert git('rev-parse', 'HEAD') == '28ec5702d82af483210b395c230b9d983ccb1802'
assert not git('status', '--porcelain')
commits = list(csv.DictReader((board / 'review-candidate-commits.tsv').open(), delimiter='\t'))
blobs = list(csv.DictReader((board / 'review-virtual-blobs.tsv').open(), delimiter='\t'))
ready = list(csv.DictReader((board / 'lead-ready.tsv').open(), delimiter='\t'))
virtual = {}
for r in commits:
    w, sha = r['worker'], r['commit']
    assert r['diff_check'] == '0'
    source = root / workers[w] / 'lean'
    sp.run(['git', 'fetch', str(source), sha], check=True)
    args = ['show', '--binary', '--full-index', '--no-decorate', '--format=fuller', sha]
    assert sp.check_output(['git', *args]) == sp.check_output(['git', '-C', str(source), *args])
    archived = board / 'patches' / f'{w}-{sha}.patch'
    fmt = 'fuller'
    if not archived.exists():
        archived = board / 'patches' / f'{sha}.patch'
        fmt = ''
    patch = sp.check_output(['git', 'show', '--binary', f'--format={fmt}', sha])
    def normalize(diff):
        # Some archived reviews use diff-only output; commit identity,
        # metadata and full frozen blobs are independently checked above.
        offset = diff.index(b'diff --git ')
        return re.sub(rb'^index [^\n]*$', b'index', diff[offset:], flags=re.M)
    assert normalize(patch) == normalize(archived.read_bytes()), sha
    sp.run(['git', 'diff', '--check', sha+'^', sha], check=True)
    rows = [b for b in blobs if b['commit'] == sha]
    assert len(rows) == int(r['paths'])
    for row in rows:
        p, before, after = row['path'], row['parent_blob'], row['new_blob']
        assert p.startswith('IGBlueprint/Lib/') and p.endswith('.lean') or (sha == '3d99b52e8a23916b55fab6120d4e25ff040589ec' and p == 'IGBlueprint/S05.lean')
        actual = virtual.get(p)
        if actual is None:
            actual = git('rev-parse', f'HEAD:{p}') if Path(p).exists() else zero
        assert actual == before, (sha, p, before, actual)
        assert git('rev-parse', f'{sha}:{p}') == after
        virtual[p] = after

for r in ready:
    p = board / r['board_source']
    assert hashlib.sha256(p.read_bytes()).hexdigest() == r['sha256']
    target = Path(r['module'].replace('.', '/') + '.lean')
    assert not target.exists() and str(target) not in virtual

with (board / 'integrated.tsv').open('w') as ledger:
    ledger.write('worker\tworker_commit\tlead_commit\tpaths\n')
    for r in commits:
        w, sha = r['worker'], r['commit']
        res = sp.run(['git', 'cherry-pick', sha], text=True, capture_output=True)
        with (board / 'cherry-picks.log').open('a') as f:
            f.write(res.stdout + res.stderr)
        assert res.returncode == 0, res.stdout + res.stderr
        for b in blobs:
            if b['commit'] == sha:
                assert git('rev-parse', f"HEAD:{b['path']}") == b['new_blob']
        ledger.write(f"{w}\t{sha}\t{git('rev-parse','HEAD')}\t{r['paths']}\n")
        ledger.flush()

for r in ready:
    source = (board / r['board_source']).read_text()
    source = re.sub(r'^#print axioms .*\n', '', source, flags=re.M).rstrip() + '\n'
    target = Path(r['module'].replace('.', '/') + '.lean')
    target.write_text(source)
print(f"Integrated {len(commits)} exact worker commits, {len(blobs)} byte-checked paths, installed {len(ready)} lead trial sources for actual verification.")
