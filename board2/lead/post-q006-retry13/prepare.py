"""Immutable, prioritized continuation after retry12; no live source mutations."""
from pathlib import Path
import csv
import hashlib
import re
import shutil

board = Path(__file__).resolve().parent
lead = board.parent
previous = lead / 'post-q006-retry12'
stable = lead / 'post-q006-direct/olean'
old = {r['module']: r for r in csv.DictReader((previous/'manifest.tsv').open(), delimiter='\t')}
status = dict(line.split('\t') for line in (previous/'results-modular/status.tsv').read_text().splitlines())
assert set(status) == set(old)
items = {}

def add(m, path):
    assert m not in items and status.get(m) != 'PASS'
    items[m] = path

# Highest-descendant downstream conditional work first. The known record
# collision clause is independent of the still-open geometric loop inputs.
add('IGBlueprint.Lib.N28_1StopKnown', lead/'downstream-28/N28_1StopKnown.lean')
# Near-complete actual continuation law and corrected exact field mixing.
for name in ('N42_1RestrictedMix','N42_1ActiveAEGeometry','N42_1ActiveKernelClose','N42_1ActiveClosedLaw','N42_1SampleActive','N42_1ComponentPair','N42_1CutLawOfCode'):
    m = 'IGBlueprint.Lib.' + name
    add(m, Path(old[m]['source']))
# Retry the actual ordinary-circle and analytic common-event chain. The
# exact N1 shared potential has its own worker verification, so the
# dependent covariance smoothing trials will use it once that check passes.
for name in ('ClosureMesh','GaussianVariance','IndexMesh','CoupledProbe','SourceMixture','ProbeRegular',
             'IndexVariance','IndexProcess','ZeroWidth','CommonReadings','OrdinaryRaw','AffineRaw',
             'AverageIdentification','MixtureTest','PushedTest','ClippedContinuity','ReflectionRead',
             'ChartScale','ChartBuffer','ChartRawLimit','ClassMixture'):
    m = 'IGBlueprint.Lib.N76_1'+name
    add(m,lead/'seventy-six-measure'/('N76_1'+name+'.lean'))

root=board/'trial-root'
content={m:p.read_bytes() for m,p in items.items()}
deps={m:[d for d in re.findall(r'(?m)^import\s+([\w.]+)',text.decode()) if d in items] for m,text in content.items()}
ordered=[]
while len(ordered)<len(items):
    ready=[m for m in items if m not in ordered and set(deps[m])<=set(ordered)]
    assert ready
    ordered.extend(ready)
with (board/'manifest.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['module','file','source','sha256','trial_dependencies','kind'])
    for m in ordered:
        path=root/(m.replace('.','/')+'.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(content[m])
        w.writerow([m,path,items[m],hashlib.sha256(content[m]).hexdigest(),','.join(deps[m]),'proof'])
(board/'HEAD').write_text((stable.parent/'cache-HEAD').read_text())
shutil.copy2(previous/'run.py',board/'run.py')
print('Prepared',len(items),'immutable prioritized private proof trials.')
