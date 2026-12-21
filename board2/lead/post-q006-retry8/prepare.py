from pathlib import Path
import csv,hashlib,re,shutil
board=Path(__file__).resolve().parent;lead=board.parent;stable=lead/'post-q006-direct'/'olean'
previous=lead/'post-q006-retry7'
assert len((previous/'results-modular'/'status.tsv').read_text().splitlines())==len(list(csv.DictReader((previous/'manifest.tsv').open(),delimiter='\t')))
d=lead/'seventy-six-measure';o=lead/'sixtyfirst-integration'/'lead-sources'
items=[
(d/'N76_1AnalyticMesh.lean','N76_1AnalyticMesh'),(d/'N76_1AnalyticEntropy.lean','N76_1AnalyticEntropy'),
(d/'N76_1SimpleMesh.lean','N76_1SimpleMesh'),(d/'N76_1TestAverage.lean','N76_1TestAverage'),
(lead/'N42_1HarmonicTransfer.lean','N42_1HarmonicTransfer'),
(d/'N76_1TargetBuffer.lean','N76_1TargetBuffer'),(d/'N76_1TargetDensity.lean','N76_1TargetDensity'),(d/'N76_1BumpScale.lean','N76_1BumpScale'),
(d/'N76_1ApproxIdentity.lean','N76_1ApproxIdentity'),
(d/'N76_1EnergyCompare.lean','N76_1EnergyCompare'),(d/'N76_1GaussianVariance.lean','N76_1GaussianVariance'),(d/'N76_1CoupledProbe.lean','N76_1CoupledProbe'),(d/'N76_1ProbeRegular.lean','N76_1ProbeRegular'),
(d/'N76_1DoubleEdges.lean','N76_1DoubleEdges'),(d/'N76_1ScaleExtension.lean','N76_1ScaleExtension'),(d/'N76_1CircleCovariance.lean','N76_1CircleCovariance'),
(o/'N42_1ReplayLocal.lean','N42_1ReplayLocal'),
(lead/'N42_1ComponentMoments.lean','N42_1ComponentMoments'),(lead/'N42_1ComponentExtendNext.lean','N42_1ComponentExtend'),(o/'N42_1ComponentPair.lean','N42_1ComponentPair'),(o/'N42_1PassiveMean.lean','N42_1PassiveMean'),
(lead/'N42_1ActiveWordRead.lean','N42_1ActiveWordRead'),(lead/'N42_1ActiveClosedLawNext.lean','N42_1ActiveClosedLaw'),(o/'N42_1SampleActive.lean','N42_1SampleActive')]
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
