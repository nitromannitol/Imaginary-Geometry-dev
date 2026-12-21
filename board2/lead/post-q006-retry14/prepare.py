"""Deterministic loop and early-stop helpers after the critical Q010
first validation was delegated to C1. All trial artifacts are private."""
from pathlib import Path
import csv
import hashlib
import re
import shutil

board = Path(__file__).resolve().parent
lead = board.parent
stable = lead/'post-q006-direct/olean'
items = {}
# Q010's first actual validation is now C1's next normal build. Avoid
# duplicating that ticket. Lead runs the deterministic/probabilistic
# downstream 28.1 chain here.
# First retry exact routine diagnostics; downstream families are ordered
# within this single admitted ticket and skipped when an input fails.
for stem in ['N42_1ComponentPair','N42_1CutLawOfCode','N76_1MixtureTest','N76_1ClippedContinuity','N76_1ReflectionRead','N76_1CoupledProbe']:
    items['IGBlueprint.Lib.'+stem]=board/'corrected-sources'/(stem+'.lean')
names=['StopKnown','GapVisit','GapStop','CollisionGap','FirstRepeat','RepeatStop',
       'VariableCap','AvoidCode','TrialRead','EarlierFailure','Early','StationaryEarly',
       'Encloses','CleanExterior','CleanReturn','InitialSlit','AntipodalSlit',
       'RadialRepeat','HoldInterior','TipCode','RepeatScreen','RelativeScreen',
       'InteriorHistory','StartInterior','HeldHistory','CleanTrial','TrialStop','TrialLaw','CleanSchedule',
       'ShiftClean','FiniteChain','CoverChain','CoverCap',
       'BankSegment','BankRestrict','BankState','BankAccessStep','BankContactStep','RightContacts','WindowEnd',
       'JordanGeom','NextExterior']
for name in names:
    stem = 'N28_1'+name
    items['IGBlueprint.Lib.'+stem] = lead/'downstream-28'/(stem+'.lean')
for stem in ['N76_1SourceMixture','N76_1ProbeRegular','N76_1IndexVariance','N76_1IndexProcess',
             'N76_1CommonReadings','N76_1OrdinaryRaw','N76_1ClassMixture','N76_1AffineRaw',
             'N76_1ChartScale','N76_1ChartBuffer','N76_1ChartRawLimit']:
    items['IGBlueprint.Lib.'+stem]=lead/'seventy-six-measure'/(stem+'.lean')
text = {m:p.read_bytes() for m,p in items.items()}
deps = {m:[d for d in re.findall(r'(?m)^import\s+([\w.]+)',raw.decode()) if d in items] for m,raw in text.items()}
root = board/'trial-root'
seen = set()
with (board/'manifest.tsv').open('w') as f:
    w = csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['module','file','source','sha256','trial_dependencies','kind'])
    for m, p in items.items():
        assert set(deps[m]) <= seen
        path = root/(m.replace('.','/')+'.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(text[m])
        w.writerow([m,path,p,hashlib.sha256(text[m]).hexdigest(),','.join(deps[m]),'support' if m.endswith(('.N28_1JordanGeom','.N28_1NextExterior')) else 'proof'])
        seen.add(m)
(board/'HEAD').write_text((stable.parent/'cache-HEAD').read_text())
shutil.copy2(lead/'post-q006-retry13/run.py',board/'run.py')
print(f'Prepared {len(items)} immutable private proof trials; Q010 first validation delegated to C1.')
