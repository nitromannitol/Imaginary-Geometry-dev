from pathlib import Path
import csv
import hashlib
import re
import shutil

lead = Path(__file__).resolve().parent
stable = lead / 'post-q006-direct'
prior = lead / 'post-q006-retry17'
board = lead / 'post-q006-retry18'
assert not board.exists()
old = list(csv.DictReader((prior / 'manifest.tsv').open(), delimiter='\t'))
status = dict(line.split('\t') for line in (prior / 'results-modular/status.tsv').read_text().splitlines())
assert len(status) == len(old)
sources = {r['module']: Path(r['source']) for r in old if status[r['module']] != 'PASS'}
kinds = {r['module']: r['kind'] for r in old}
# Failed historical draft snapshots have new board revisions. Keep the old
# trial and earlier archive bytes immutable for their original evidence.
for name in ['MappedGeometry', 'Allowed', 'FlowReadings', 'ExecuteExact', 'Progress']:
    module = 'IGBlueprint.Lib.N42_1' + name
    assert status[module] == 'FAIL'
    sources[module] = lead / ('N42_1' + name + '.lean')
# Add the actual 27.5 independent proof trial. Deck is a prospective
# relocation of already-proved declarations. Its dependent results are
# support until the original owners have both been checked and relocated.
for p in sorted((lead / 'downstream-27_5').glob('N27_5*.lean')):
    module = 'IGBlueprint.Lib.' + p.stem
    sources[module] = p
    kinds[module] = 'support' if p.stem == 'N27_5Deck' else 'proof'
selected = {}
visiting = set()

def visit(module):
    if module in selected:
        return
    assert module not in visiting, module
    if module not in sources:
        if module.startswith('IGBlueprint.'):
            assert (stable / 'olean' / (module.replace('.', '/') + '.olean')).exists(), module
        return
    visiting.add(module)
    src = sources[module]
    text = src.read_text()
    assert not re.search(r'\b(sorry|admit)\b', re.sub(r'/-.*?-/', '', re.sub(r'--[^\n]*', '', text), flags=re.S)), src
    deps = re.findall(r'^import (\S+)', text, re.M)
    for dep in deps:
        visit(dep)
    if any(kinds.get(dep) == 'support' for dep in deps):
        kinds[module] = 'support'
    selected[module] = (src, deps)
    visiting.remove(module)

for module in sources:
    visit(module)
board.mkdir()
root = board / 'trial-root'
with (board / 'manifest.tsv').open('w') as f:
    writer = csv.writer(f, delimiter='\t', lineterminator='\n')
    writer.writerow(['module', 'file', 'source', 'sha256', 'trial_dependencies', 'kind'])
    for module, (src, deps) in selected.items():
        target = root / (module.replace('.', '/') + '.lean')
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, target)
        writer.writerow([module, str(target), str(src), hashlib.sha256(target.read_bytes()).hexdigest(),
                         ','.join(dep for dep in deps if dep in selected), kinds[module]])
(board / 'HEAD').write_text((stable / 'cache-HEAD').read_text())
shutil.copy2(prior / 'run.py', board / 'run.py')
print(f'Prepared {len(selected)} immutable module trials, including {sum(kinds[m] == "support" for m in selected)} prospective-revision support modules.')
