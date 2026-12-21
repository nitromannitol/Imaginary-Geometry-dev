from pathlib import Path
import csv, hashlib, re, shutil
lead = Path(__file__).resolve().parent
stable = lead/'post-q006-direct'
prior = lead/'post-q006-retry15'
board = lead/'post-q006-retry16'
assert not board.exists()
old = list(csv.DictReader((prior/'manifest.tsv').open(),delimiter='\t'))
status = dict(line.split('\t') for line in (prior/'results-modular/status.tsv').read_text().splitlines())
assert len(status)==len(old)
sources = {r['module']:Path(r['source']) for r in old if status[r['module']]!='PASS'}
kinds = {r['module']:r['kind'] for r in old}
def add(p,name=None,kind='proof'):
    m='IGBlueprint.Lib.'+(name or p.stem)
    sources[m]=p
    kinds[m]=kind
    return m
add(lead/'N42_1ActiveClosedLawSplit.lean','N42_1ActiveClosedLaw')
for name in ['ActiveConclude','AdvanceField','AdvanceFlow','AdvanceFiber','AdvanceMix']:
    add(lead/f'N42_1{name}.lean')
d=lead/'downstream-28'
add(d/'N23_1StationaryFrontier.revised.lean','N23_1StationaryFrontier','support')
for name in ['InvRead','LaunchFiber','LaunchRead','NoLaunchReturn','BankOutcome','BankMirror','BankTests','BankCodeEquiv','RadialBankEvent','StationaryWindows','CloseGap','ClosedAccess','RetainedPlane','NextPhysical','IntervalRule','Assembly']:
    add(d/f'N28_1{name}.lean',kind='support' if name in ('StationaryWindows','CloseGap','NextPhysical','IntervalRule','Assembly') else 'proof')
selected={}
visiting=set()
def visit(m):
    if m in selected:return
    assert m not in visiting,m
    if m not in sources:
        if m.startswith('IGBlueprint.'):
            assert (stable/'olean'/(m.replace('.','/')+'.olean')).exists(),m
        return
    visiting.add(m)
    p=sources[m]
    text=p.read_text()
    assert not re.search(r'\b(sorry|admit)\b',re.sub(r'/-.*?-/', '', re.sub(r'--[^\n]*', '', text), flags=re.S)),p
    deps=re.findall(r'^import (\S+)',text,re.M)
    for dep in deps:visit(dep)
    if any(kinds.get(x)=='support' for x in deps):
        kinds[m]='support'
    selected[m]=(p,deps)
    visiting.remove(m)
for m in sources:visit(m)
board.mkdir()
root=board/'trial-root'
with (board/'manifest.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['module','file','source','sha256','trial_dependencies','kind'])
    for m,(p,deps) in selected.items():
        dst=root/(m.replace('.','/')+'.lean')
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(p,dst)
        w.writerow([m,str(dst),str(p),hashlib.sha256(dst.read_bytes()).hexdigest(),','.join(d for d in deps if d in selected),kinds[m]])
(board/'HEAD').write_text((stable/'cache-HEAD').read_text())
shutil.copy2(prior/'run.py',board/'run.py')
print(f'Prepared {len(selected)} immutable module trials, including {sum(kinds[m]=="support" for m in selected)} prospective-revision support modules.')
