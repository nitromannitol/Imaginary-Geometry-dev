from pathlib import Path
import re,hashlib,shutil
b=Path('../../board2/w1').resolve(); d=b/'queue-rebalance-1740'; d.mkdir(exist_ok=True); (d/'results').mkdir(exist_ok=True)
shutil.copy(b/'queue-rebalance-1700/run-batch.sh',d/'run-batch.sh')
mods=[('ForceCloseStop','ForceCloseStopLast'),('SlabFieldIntegrability','SlabFieldIntegrabilityLast'),('AbsoluteModeProcesses','AbsoluteModeProcessesLast'),('AbsoluteGapIto','AbsoluteGapItoFinal'),('RelativeForceFromGap','RelativeForceFromGapLast'),('BoundedModeStops','BoundedModeStopsNext'),('CanonicalGapVersion','CanonicalGapVersionNext'),('SlabJointProduct','SlabJointProductNext'),('FiberUniqueRead','FiberUniqueReadNext'),('RelativeNoCollisionStop','RelativeNoCollisionStopNext'),('StationaryComparisonEvent','StationaryComparisonEvent'),('WienerPathJoint','WienerPathJoint'),('CompletedGapEquation','CompletedGapEquation'),('ForceExhaustion','ForceExhaustion')]
paths=[]
for m,s in mods:
 m='N22_1'+m; src=b/'recovery'/('N22_1'+s+'Draft.lean')
 dest=Path('IGBlueprint/Lib')/(m+'.lean')
 dest.write_text('\n'.join(l for l in src.read_text().splitlines() if not l.startswith('#print axioms'))+'\n')
 names=re.findall(r'^(?:theorem|def) (\w+)',dest.read_text(),re.M)
 audit=d/('Audit'+m+'.lean'); audit.write_text('import IGBlueprint.Lib.'+m+'\n'+''.join('#print axioms IGBlueprint.Lib.N22_1.'+n+'\n' for n in names))
 paths.extend([dest.resolve(),audit])
direct=[b/'recovery'/('N22_1'+n+'Draft.lean') for n in ['StationaryAbsoluteGapSplitNext','AbsoluteCompletedPathLawFinal','ModesForceLocalization','PuncturedTestApproxNext','RayLawFromCompletedAngles','CompletedTwistAssembly','CompletedCenterRestart','AbsoluteCompletedGap']]
(d/'modules.txt').write_text(''.join('N22_1'+m+'\n' for m,_ in mods))
(d/'sources.txt').write_text(''.join(str(p)+'\n' for p in direct))
(d/'hashes.txt').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in paths+direct))
