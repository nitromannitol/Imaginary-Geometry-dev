from pathlib import Path
import re,csv,collections
lead=Path(__file__).resolve().parent
srcs=lead/'sixtyfirst-integration/lead-sources'
archive=lead/'seventysixth-integration/lead-sources'
repo=Path.cwd()
r16={r['module']:Path(r['source']) for r in csv.DictReader((lead/'post-q006-retry16/manifest.tsv').open(),delimiter='\t')}
new='AdvanceTransfer CanonRun SampleGeometry SegmentGeometry FlowAdvance FlowZero WalkAdvance Completion InitialInvariant ForceCode RegularWord GeomCarrier LaunchCarrier LaunchSpec LaunchMix StepGeometry RankAdvance ActiveTests AmbientFiber AmbientHarmonic RefinedDomain PriorAt PriorFiber ChartAffine ReplayInvariant ShapeStep StateInvariant SampledDomain ConstantFiber RefineObservation AmbientStepFiber AmbientInduct ActiveInduct GeometryInduct CodeInitial Strict'.split()
fixed='Allowed ConnectorHeights ConnectorOpen InitialGeometry MappedGeometry Progress FlowReadings GenericReading ExecuteExact FreshJoin RayRecords RealFresh'.split()
sel={f'IGBlueprint.Lib.N42_1{n}':lead/f'N42_1{n}.lean' for n in new}
sel.update({f'IGBlueprint.Lib.N42_1{n}':srcs/f'N42_1{n}.lean' for n in fixed})
sel.update(r16)
seen={};parents={};todo=collections.deque([('IGBlueprint.Lib.N42_1Strict',[])])
while todo:
    m,chain=todo.popleft()
    if m in seen or not m.startswith('IGBlueprint.'):continue
    p=sel.get(m,repo/(m.replace('.','/')+'.lean'))
    if not p.is_file() and m.startswith('IGBlueprint.Lib.'):
        p=next((p for p in [archive/(m.rsplit('.',1)[1]+'.lean'),srcs/(m.rsplit('.',1)[1]+'.lean'),lead/(m.rsplit('.',1)[1]+'.lean')] if p.is_file()),p)
        if p.is_file():sel[m]=p
    assert p.is_file(),m
    seen[m]=p;parents[m]=chain
    for d in re.findall(r'^import (\S+)',p.read_text(),re.M):todo.append((d,chain+[m]))
assert 'IGBlueprint.S42Continuation' not in seen,parents.get('IGBlueprint.S42Continuation')
# Separate DFS verifies that the transitive import closure has no cycle.
complete=set();active=set()
def visit(m):
    if m in complete or m not in seen:return
    assert m not in active,m
    active.add(m)
    for d in re.findall(r'^import (\S+)',seen[m].read_text(),re.M):visit(d)
    active.remove(m);complete.add(m)
visit('IGBlueprint.Lib.N42_1Strict')
additional=[(m,p) for m,p in seen.items() if m in sel and m not in r16 and p.parent!=archive]
print(f'Root closure {len(seen)} modules, acyclic, excludes S42Continuation; {len(additional)} newly drafted or repaired modules, plus immutable R16 and archived PASS dependencies.')
with (lead/'r17-42-root-sources.tsv').open('w') as f:
    for m,p in additional:f.write(f'{m}\t{p}\n')
with (lead/'r17-42-root-closure.tsv').open('w') as f:
    for m,p in sorted(seen.items()): f.write(f'{m}\t{p}\n')
