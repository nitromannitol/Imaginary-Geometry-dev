"""Snapshot the next immutable board trials after retry5 is complete."""
from pathlib import Path
import csv, hashlib, re, shutil
board = Path(__file__).resolve().parent
lead = board.parent
stable = lead / 'post-q006-direct' / 'olean'
previous = lead / 'post-q006-retry5'
assert len((previous / 'results-modular' / 'status.tsv').read_text().splitlines()) == len(list(csv.DictReader((previous/'manifest.tsv').open(),delimiter='\t')))
source42 = lead/'sixtyfirst-integration'/'lead-sources'
source76 = lead/'seventy-six-measure'
items = [
 (source76/'N76_1AnalyticCoefficients.lean','N76_1AnalyticCoefficients'),
 (source76/'N76_1FiniteMesh.lean','N76_1FiniteMesh'),
 (source76/'N76_1AnalyticMesh.lean','N76_1AnalyticMesh'),
 (source76/'N76_1AnalyticEntropy.lean','N76_1AnalyticEntropy'),
 (source76/'N76_1SimpleMesh.lean','N76_1SimpleMesh'),
 (source76/'N76_1TestAverage.lean','N76_1TestAverage'),
 (lead/'N42_1HarmonicTransfer.lean','N42_1HarmonicTransfer'),
 (lead/'N42_1MeanTransport.lean','N42_1MeanTransport'),
 (source42/'N42_1MarkOrigin.lean','N42_1MarkOrigin'),
 (source42/'N42_1ActiveDomain.lean','N42_1ActiveDomain'),
 (source76/'N76_1ChainEvent.lean','N76_1ChainEvent'),
 (source76/'N76_1ProbeMass.lean','N76_1ProbeMass'),
 (source76/'N76_1GaussianEdges.lean','N76_1GaussianEdges'),
 (source76/'N76_1TargetSmooth.lean','N76_1TargetSmooth'),
 (source76/'N76_1TargetBuffer.lean','N76_1TargetBuffer'),
 (source76/'N76_1TargetDensity.lean','N76_1TargetDensity'),
 (source76/'N76_1BumpScale.lean','N76_1BumpScale'),
 (source76/'N76_1ConvolutionJets.lean','N76_1ConvolutionJets'),
 (source76/'N76_1ApproxIdentity.lean','N76_1ApproxIdentity'),
 (source42/'N42_1ActiveClosedLaw.lean','N42_1ActiveClosedLaw'),
 (source42/'N42_1SampleActive.lean','N42_1SampleActive'),
 (lead/'N42_1RecordAgreementBase.lean','N42_1RecordAgreementBase'),
 (lead/'N42_1RecordAgreementNext.lean','N42_1RecordAgreement'),
]
if (stable/'GaussianLQG/Energy/Coupling.olean').exists() and (stable/'GaussianLQG/Field/Realization/Potential.olean').exists():
    items.extend([(source76/'N76_1EnergyCompare.lean','N76_1EnergyCompare'),(source76/'N76_1GaussianVariance.lean','N76_1GaussianVariance')])
# Reuse an exact PASS module, and select repairs only for unsuccessful inputs.
passed={row.split('\t')[0].split('.')[-1] for row in (previous/'results-modular'/'status.tsv').read_text().splitlines() if row.endswith('\tPASS')}
if 'N42_1RecordAgreement' in passed:
    items=[(src,m) for src,m in items if not m.startswith('N42_1RecordAgreement')]
items=[(src,m) for src,m in items if m not in passed]
mods={f'IGBlueprint.Lib.{m}' for _,m in items}
root=board/'trial-root'/'IGBlueprint'/'Lib'
root.mkdir(parents=True,exist_ok=True)
with (board/'manifest.tsv').open('w') as handle:
    writer=csv.writer(handle,delimiter='\t',lineterminator='\n')
    writer.writerow(['module','file','source','sha256','trial_dependencies'])
    seen=set()
    for source,name in items:
        target=root/(name+'.lean')
        content=source.read_bytes()
        target.write_bytes(content)
        dependencies=[m for m in re.findall(r'(?m)^import\s+([\w.]+)',content.decode()) if m in mods]
        assert set(dependencies)<=seen,(name,dependencies,seen)
        module='IGBlueprint.Lib.'+name
        seen.add(module)
        writer.writerow([module,target,source,hashlib.sha256(content).hexdigest(),','.join(dependencies)])
(board/'HEAD').write_text((stable.parent/'cache-HEAD').read_text())
shutil.copy2(previous/'run.py',board/'run.py')
print('Prepared',len(items),'immutable private trials.')
