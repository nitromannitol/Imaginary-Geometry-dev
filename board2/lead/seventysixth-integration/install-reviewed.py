"""Install the already reviewed batch after the previous candidate is published."""
from pathlib import Path
import csv
import re
import subprocess as sp
import sys

board = Path(__file__).resolve().parent
root = Path.cwd().parent.parent
workers = {'w1': 'sol1', 'w2': 'sol2', 'w3': 'sol3', 'c1': 'claude1', 'c2': 'claude2', 'n1': 'neon1', 'n2': 'neon2', 'n3': 'neon3', 'n4': 'neon4', 'n5': 'neon5'}

def git(*args):
    return sp.check_output(['git', *args], text=True).strip()

expected = sys.argv[1]
sp.run([sys.executable, str(board / 'preflight.py'), expected], check=True)
commits = list(csv.DictReader((board / 'review-candidate-commits.tsv').open(), delimiter='\t'))
blobs = list(csv.DictReader((board / 'review-virtual-blobs.tsv').open(), delimiter='\t'))
ready = list(csv.DictReader((board / 'lead-ready.tsv').open(), delimiter='\t'))
for row in commits:
    w, sha = row['worker'], row['commit']
    source = root / workers[w] / 'lean'
    # A worker can publish a descendant while we fetch, so the exact
    # reviewed commit may cease to be an advertised local ref. It is also
    # published on GitHub. In either case verify the full patch below.
    if sp.run(['git', 'cat-file', '-e', f'{sha}^{{commit}}'], stderr=sp.DEVNULL).returncode:
        if sp.run(['git', 'fetch', str(source), sha]).returncode:
            sp.run(['git', 'fetch', 'github', sha], check=True)
    args = ['show', '--binary', '--full-index', '--no-decorate', '--format=fuller', sha]
    assert sp.check_output(['git', *args]) == sp.check_output(['git', '-C', str(source), *args])

with (board / 'integrated.tsv').open('w') as ledger:
    ledger.write('worker\tworker_commit\tlead_commit\tpaths\n')
    for row in commits:
        w, sha = row['worker'], row['commit']
        result = sp.run(['git', 'cherry-pick', sha], text=True, capture_output=True)
        with (board / 'cherry-picks.log').open('a') as log:
            log.write(result.stdout + result.stderr)
        assert result.returncode == 0, result.stdout + result.stderr
        for blob in blobs:
            if blob['commit'] == sha:
                assert git('rev-parse', f"HEAD:{blob['path']}") == blob['new_blob']
        ledger.write(f"{w}\t{sha}\t{git('rev-parse','HEAD')}\t{row['paths']}\n")
        ledger.flush()

# Preserve the exact reviewed commits first, then remove only the
# recorded trailing-space lines in a separate commit.
white=list(csv.DictReader((board/'whitespace.tsv').open(),delimiter='\t'))
changed=set()
for row in white:
    path=Path(row['path']);number=int(row['line'])
    lines=path.read_text().splitlines(keepends=True)
    original=sp.check_output(['git','show',f"{row['commit']}:{path}"],text=True).splitlines(keepends=True)[number-1]
    assert lines[number-1]==original and original.endswith(' \n'),(path,number)
    lines[number-1]=original.rstrip(' \n')+'\n'
    path.write_text(''.join(lines));changed.add(str(path))
if changed:
    sp.run(['git','diff','--check'],check=True)
    sp.run(['git','add','--',*sorted(changed)],check=True)
    sp.run(['git','commit','-m','Remove recorded trailing whitespace from endpoint proof.'],check=True)

for row in ready:
    source = (board / row['board_source']).read_text()
    source = re.sub(r'^#print axioms .*\n', '', source, flags=re.M).rstrip() + '\n'
    target = Path(row['module'].replace('.', '/') + '.lean')
    assert (git('rev-parse',f'HEAD:{target}') if target.exists() else '0'*40)==row['before_blob']
    target.write_text(source)
print(f'Installed {len(commits)} exact worker commits and {len(ready)} lead proof sources .')
