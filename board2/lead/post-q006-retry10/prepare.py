from pathlib import Path
import csv,hashlib,re,shutil
board=Path(__file__).resolve().parent;lead=board.parent;stable=lead/'post-q006-direct'/'olean'
previous=lead/'post-q006-retry9'
assert len((previous/'results-modular'/'status.tsv').read_text().splitlines())==len(list(csv.DictReader((previous/'manifest.tsv').open(),delimiter='\t')))
d=lead/'seventy-six-measure';o=lead/'sixtyfirst-integration'/'lead-sources'
items=[
(d/'N76_1AnalyticEntropy.lean','N76_1AnalyticEntropy'),(d/'N76_1ClosureMesh.lean','N76_1ClosureMesh'),(d/'N76_1CircleIndex.lean','N76_1CircleIndex'),(d/'N76_1IndexMesh.lean','N76_1IndexMesh'),(d/'N76_1ChartGeometry.lean','N76_1ChartGeometry'),
(d/'N76_1TestAverage.lean','N76_1TestAverage'),

(d/'N76_1BumpScale.lean','N76_1BumpScale'),(d/'N76_1BumpJets.lean','N76_1BumpJets'),(d/'N76_1TargetContinuity.lean','N76_1TargetContinuity'),

(d/'N76_1EnergyCompare.lean','N76_1EnergyCompare'),(d/'N76_1GaussianVariance.lean','N76_1GaussianVariance'),(d/'N76_1CoupledProbe.lean','N76_1CoupledProbe'),(d/'N76_1SourceMixture.lean','N76_1SourceMixture'),(d/'N76_1ProbeRegular.lean','N76_1ProbeRegular'),
(d/'N76_1ScaleExtension.lean','N76_1ScaleExtension'),

(lead/'N42_1ComponentL1.lean','N42_1ComponentL1'),(lead/'N42_1ComponentExtendNext.lean','N42_1ComponentExtend'),(o/'N42_1ComponentPair.lean','N42_1ComponentPair'),(o/'N42_1PassiveMean.lean','N42_1PassiveMean'),
(lead/'N42_1ActiveGeometry.lean','N42_1ActiveGeometry'),(lead/'N42_1ActiveClosedLawNext.lean','N42_1ActiveClosedLaw'),(o/'N42_1SampleActive.lean','N42_1SampleActive')]
mods={f'IGBlueprint.Lib.{m}' for _,m in items};root=board/'trial-root'/'IGBlueprint'/'Lib';root.mkdir(parents=True,exist_ok=True)
with (board/'manifest.tsv').open('w') as handle:
    writer=csv.writer(handle,delimiter='\t',lineterminator='\n');writer.writerow(['module','file','source','sha256','trial_dependencies']);seen=set()
    for source,name in items:
        target=root/(name+'.lean');content=source.read_bytes();target.write_bytes(content)
        dependencies=[m for m in re.findall(r'(?m)^import\s+([\w.]+)',content.decode()) if m in mods]
        assert set(dependencies)<=seen,(name,dependencies,seen)
        module='IGBlueprint.Lib.'+name; seen.add(module);writer.writerow([module,target,source,hashlib.sha256(content).hexdigest(),','.join(dependencies)])
(board/'HEAD').write_text((stable.parent/'cache-HEAD').read_text());shutil.copy2(previous/'run.py',board/'run.py')
print('Prepared',len(items),'immutable private trials, four-minute per-file developmental budget.')
