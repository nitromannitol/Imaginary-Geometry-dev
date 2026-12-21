"""Verify the exact reviewed worker patches and board sources before integration."""
from pathlib import Path
import csv
import hashlib
import re
import subprocess as sp
import sys

board = Path(__file__).resolve().parent
tree = Path.cwd()
root = tree.parent.parent
zero = '0' * 40
workers = {'w1': 'sol1', 'w2': 'sol2', 'w3': 'sol3', 'c1': 'claude1', 'c2': 'claude2', 'n1': 'neon1', 'n2': 'neon2', 'n3': 'neon3', 'n4': 'neon4', 'n5': 'neon5'}

def git(*args, repo=tree):
    return sp.check_output(['git', '-C', str(repo), *args], text=True).strip()

def git_bytes(*args, repo=tree):
    return sp.check_output(['git', '-C', str(repo), *args])

def normalize(diff):
    offset = diff.index(b'diff --git ')
    return re.sub(rb'^index [^\n]*$', b'index', diff[offset:], flags=re.M)

expected = sys.argv[1]
assert git('rev-parse', 'HEAD') == expected
assert not git('status', '--porcelain')
commits = list(csv.DictReader((board / 'review-candidate-commits.tsv').open(), delimiter='\t'))
blobs = list(csv.DictReader((board / 'review-virtual-blobs.tsv').open(), delimiter='\t'))
ready = list(csv.DictReader((board / 'lead-ready.tsv').open(), delimiter='\t'))
virtual = {}
virtual_sources = {}
whitespace = []
for r in commits:
    w, sha = r['worker'], r['commit']
    repo = root / workers[w] / 'lean'
    assert git('rev-parse', sha, repo=repo) == sha
    archived = board / 'patches' / f'{w}-{sha}.patch'
    assert normalize(git_bytes('show', '--binary', '--format=fuller', sha, repo=repo)) == normalize(archived.read_bytes()), sha
    check = sp.run(['git', '-C', str(repo), 'diff', '--check', sha+'^', sha], text=True, capture_output=True)
    assert check.returncode == int(r['diff_check']), (sha, check.stdout, check.stderr)
    if check.returncode:
        assert not check.stderr and all('trailing whitespace.' in line for line in check.stdout.splitlines() if not line.startswith('+')), check.stdout
        for line in check.stdout.splitlines():
            if 'trailing whitespace.' in line:
                path, number, _ = line.split(':', 2)
                whitespace.append((sha, path, int(number)))
    paths = git('diff-tree', '--no-commit-id', '--name-only', '-r', sha, repo=repo).splitlines()
    rows = [b for b in blobs if b['commit'] == sha]
    assert set(paths) == {b['path'] for b in rows} and len(rows) == int(r['paths'])
    for row in rows:
        p, before, after = row['path'], row['parent_blob'], row['new_blob']
        assert (p.startswith('IGBlueprint/Lib/') and p.endswith('.lean')) or (w=='w3' and p=='IGBlueprint/S15Shore.lean' and sha=='6f6c72fb60238ad8741771fd3b0d7570d0b6dbb7') or (w=='w1' and p=='IGBlueprint/S22.lean' and sha=='0a36671f226428153ad785e1c058629f6c4e484c') or (w=='n1' and p=='IGBlueprint/S14.lean' and sha=='40c5a8a98181f0962322d8a2578aff838a9a4e9c')
        actual = virtual.get(p)
        if actual is None:
            actual = git('rev-parse', f'HEAD:{p}') if Path(p).exists() else zero
        assert actual == before, (sha, p, before, actual)
        assert git('rev-parse', f'{sha}:{p}', repo=repo) == after
        virtual[p] = after
        virtual_sources[p[:-5].replace("/", ".")] = git_bytes("show", f"{sha}:{p}", repo=repo).decode()

for r in ready:
    p = board / r['board_source']
    assert hashlib.sha256(p.read_bytes()).hexdigest() == r['sha256']
    target = Path(r['module'].replace('.', '/') + '.lean')
    assert str(target) not in virtual
    assert (git('rev-parse',f'HEAD:{target}') if target.exists() else zero)==r['before_blob']
    virtual_sources[r["module"]] = p.read_text()

# Verify the local import closure of the whole root and each reviewed helper
# against the virtual merged sources, including previously absent files.
pending = list(virtual_sources) + ['IGBlueprint']
visited = set()
while pending:
    module = pending.pop()
    if module in visited:
        continue
    visited.add(module)
    if module in virtual_sources:
        source = virtual_sources[module]
    else:
        path = Path(module.replace('.', '/') + '.lean')
        assert path.exists(), f'missing local import {module}'
        source = path.read_text()
    pending.extend(re.findall(r'^import (IGBlueprint(?:\.\S+)?)', source, re.M))
print(f'Local import closure PASS: {len(visited)} modules.')

print(f'Preflight PASS {expected}: {len(commits)} exact worker commits; {len(virtual)} paths; {len(ready)} board sources.')
for row in whitespace:
    print('Recorded trailing whitespace:', *row)
