"""Prepare an exact dependency-ordered private direct-module trial."""
from pathlib import Path
import csv,hashlib,re,shutil,subprocess,sys

board=Path(__file__).resolve().parent
lead=board.parent
checkout=Path.cwd()
sha=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert sha==sys.argv[1]
assert not subprocess.check_output(['git','status','--porcelain'],text=True).strip()
draftbase=lead/'sixtyfirst-integration'
directories=[draftbase/'lead-sources',lead/'seventy-six-measure',draftbase/'acyclic-sources']
sources={f'IGBlueprint.Lib.{p.stem}':p for d in directories for p in d.glob('N*.lean')}
# Only these existing modules have intentional prospective, acyclic revisions.
overrides={'IGBlueprint.Lib.N42_1CutLawCongr','IGBlueprint.Lib.N42_1UniformTermination'}
selected={}
visiting=set()
def visit(m):
    if m in selected:return
    assert m not in visiting,f'draft cycle {m}'
    if m not in sources:return
    if Path(m.replace('.','/')+'.lean').exists() and m not in overrides:return
    visiting.add(m)
    p=sources[m]
    deps=re.findall(r'^import (\S+)$',p.read_text(),re.M)
    for dep in deps:visit(dep)
    selected[m]=(p,deps)
    visiting.remove(m)
targets=[
 'N42_1StepProgress','N42_1Spec','N42_1CutLawCongr','N42_1UniformTermination','N42_1Complete',
 'N42_1SurvivingMarks','N42_1JoinGeometry','N42_1ConnectorRead','N42_1InitialLaw',
 'N42_1StopVersion','N42_1ClosedCurveLaw','N42_1LaunchClosedLaw','N42_1SampleClosed','N42_1ActiveClosedLaw',
 'N42_1ForwardFresh','N42_1RayProfile','N42_1InitialGeometry','N42_1Allowed',
 'N42_1FlowReadings','N42_1ConnectorHeights','N42_1MappedGeometry','N42_1ConnectorOpen',
 'N42_1StrandGeometry','N42_1BankAvoid','N42_1RealFresh','N42_1LiveChart','N42_1ZipAccess','N42_1Progress','N42_1GenericReading','N42_1ConnectorLaw',
 'N42_1RecordUpdate','N42_1FieldUpdate','N42_1EventRead','N42_1RecordAgreement','N42_1Iteration',
 'N42_1EventExact','N42_1UpdateExact','N42_1ExecuteExact','N42_1RecordReplay','N42_1InfoCode','N42_1CutLawOfCode',
 'N42_1ComponentPair','N42_1PassiveMean','N42_1ActiveTransfer','N42_1SampleActive',
 'N76_1CircleKernel','N76_1CircleRead','N76_1WeightedReader','N76_1Reflection','N76_1MollifierMass','N76_1CirclePatch',
 'N76_1VagueLocal','N76_1VagueCertificate','N76_1VagueReader','N76_1InwardRead','N76_1Readings'
]
for t in targets:visit('IGBlueprint.Lib.'+t)
root=board/'trial-root'
with (board/'manifest.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['module','file','source','sha256','trial_dependencies'])
    for m,(p,deps) in selected.items():
        dst=root/(m.replace('.','/')+'.lean')
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(p,dst)
        w.writerow([m,str(dst),str(p),hashlib.sha256(dst.read_bytes()).hexdigest(),','.join(d for d in deps if d in selected)])
# Exact frozen-current defeq probe, after the prospective Spec has emitted.
p=draftbase/'AcyclicSpecCheck.lean'
dst=root/'AcyclicSpecCheck.lean'
shutil.copy2(p,dst)
(board/'spec-check.sha256').write_text(hashlib.sha256(dst.read_bytes()).hexdigest()+'  '+str(dst)+'\n')
(board/'HEAD').write_text(sha+'\n')
print('Prepared',len(selected),'exact independent module checks against',sha)
