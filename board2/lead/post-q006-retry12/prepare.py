"""Prepare immutable private proof inputs after retry11 has finished."""
from pathlib import Path
import csv
import hashlib
import re
import shutil

board = Path(__file__).resolve().parent
lead = board.parent
previous = lead / 'post-q006-retry11'
stable = lead / 'post-q006-direct' / 'olean'
old = list(csv.DictReader((previous / 'manifest.tsv').open(), delimiter='\t'))
status = dict(line.split('\t') for line in (previous / 'results-modular/status.tsv').read_text().splitlines())
assert set(status) == {row['module'] for row in old}
source = lead / 'seventy-six-measure'
legacy = lead / 'sixtyfirst-integration/lead-sources'
items = {}

def add(module, path, kind='proof'):
    assert module not in items
    items[module] = (path, kind)

# The original upstream dependency is unchanged. Its private compilation is
# only to supply the Gaussian limit theorem for the lead's own trial.
upstream = 'LQGMetric.Field.CircleAvgIndep'
if not (stable / (upstream.replace('.', '/') + '.olean')).exists():
    add(upstream, Path.cwd() / 'ig/lqg_metric/LQGMetric/Field/CircleAvgIndep.lean', 'support')
# N1 owns the single shared potential definition. A private exact snapshot
# can test the lead's consumers while N1's own actual verification proceeds.
potential = 'IGBlueprint.Lib.N76_1FreeWindowPotential'
if not (stable / (potential.replace('.', '/') + '.olean')).exists():
    add(potential, lead.parent / 'n1/n76_1_drafts/N76_1FreeWindowPotential.lean', 'support')

for row in old:
    if status[row['module']] != 'PASS':
        add(row['module'], Path(row['source']))

add('IGBlueprint.Lib.N42_1RestrictedMix', lead / 'N42_1RestrictedMix.lean')
add('IGBlueprint.Lib.N42_1ActiveAEGeometry', lead / 'N42_1ActiveAEGeometry.lean')
add('IGBlueprint.Lib.N42_1ActiveKernelClose', lead / 'N42_1ActiveKernelClose.lean')

for name in (
    'N42_1Allowed', 'N42_1ConnectorOpen', 'N42_1ConnectorHeights',
    'N42_1InitialGeometry', 'N42_1GenericReading', 'N42_1FlowReadings',
    'N42_1MappedGeometry', 'N42_1FreshJoin', 'N42_1RayRecords',
    'N42_1RealFresh', 'N42_1Progress', 'N42_1EventExact',
    'N42_1UpdateExact', 'N42_1ExecuteExact', 'N42_1RecordReplay',
    'N42_1InfoCode', 'N42_1CutLawOfCode',
):
    candidate = board / 'corrected-sources' / (name + '.lean')
    add('IGBlueprint.Lib.' + name, candidate if candidate.exists() else legacy / (name + '.lean'))

for name in (
    'ZeroWidth', 'CommonReadings', 'ChartIndex', 'OrdinaryRaw', 'AffineRaw', 'ProcessLaw',
    'AverageIdentification', 'MixtureTest', 'PushedTest', 'ClippedContinuity', 'ReflectionRead',
    'PotentialSmoothing', 'PotentialLimit', 'CovarianceLimit', 'ActualCovariance', 'ActualDiffLaw',
):
    module = 'IGBlueprint.Lib.N76_1' + name
    add(module, source / ('N76_1' + name + '.lean'))

root = board / 'trial-root'
text = {module: path.read_bytes() for module, (path, _) in items.items()}
deps = {module: [d for d in re.findall(r'(?m)^import\s+([\w.]+)', data.decode()) if d in items] for module, data in text.items()}
ordered = []
while len(ordered) < len(items):
    ready = [m for m in items if m not in ordered and set(deps[m]) <= set(ordered)]
    assert ready, 'Cyclic private trial inputs'
    ordered.extend(ready)
with (board / 'manifest.tsv').open('w') as f:
    writer = csv.writer(f, delimiter='\t', lineterminator='\n')
    writer.writerow(['module', 'file', 'source', 'sha256', 'trial_dependencies', 'kind'])
    for module in ordered:
        original, kind = items[module]
        destination = root / (module.replace('.', '/') + '.lean')
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(text[module])
        writer.writerow([module, destination, original, hashlib.sha256(text[module]).hexdigest(), ','.join(deps[module]), kind])
(board / 'HEAD').write_text((stable.parent / 'cache-HEAD').read_text())
shutil.copy2(previous / 'run.py', board / 'run.py')
print('Prepared', len(items), 'immutable private trials, including clearly marked private support modules.')
