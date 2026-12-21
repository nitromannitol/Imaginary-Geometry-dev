from pathlib import Path
import subprocess as s
import re
b=Path('../../board2/lead').resolve(); d=b/'fiftyninth-integration'
# Copy the independently elaborated lead helper modules, and omit the
# scratch-only #print axioms queries from the installed library sources.
for folder in [d/'lead-sources',b/'sixtieth-integration'/'lead-sources']:
 for p in sorted(folder.glob('*.lean')):
  assert p.name in {'N72_10DriftLaw.lean','N72_10Scalar.lean','N42_1Sampler.lean','N42_1Angle.lean'},p
  t=Path('IGBlueprint/Lib')/p.name; assert not t.exists()
  text=p.read_text(); text=re.sub(r'^#print axioms .*\n','',text,flags=re.M).rstrip()+'\n';t.write_text(text)
# Replace the exact original 72.10 proof placeholder. Verify the theorem
# statement in the independent trial equals the frozen source in every byte.
p=Path('IGBlueprint/S72Threshold.lean'); old=p.read_text()
proof=(d/'N72_10ProofBody.lean').read_text().rstrip()
header=proof.split(' := by\n',1)[0]+' := by\n'
assert old.count(header+'  sorry')==1
new=old.replace(header+'  sorry',proof).replace('import IGBlueprint.S72Cone\n','import IGBlueprint.S72Cone\nimport IGBlueprint.Lib.N72_10DriftLaw\nimport IGBlueprint.Lib.N72_10Scalar\n',1)
p.write_text(new)
# W2's exact read-only board draft, with reviewed approved Lib imports and
# proof body only. Preserve the independently working n5_2 root placeholder.
p=Path('IGBlueprint/S05.lean'); old=p.read_text(); draft=(b/'../w2/S05-after-actual-4.1.lean').resolve().read_text()
imports='import IGBlueprint.Lib.N5_4CorridorLaw\nimport IGBlueprint.Lib.N4_1ExperimentEquivActual\n'
assert imports in draft
assert old.count('Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} := by\n  sorry')==1
marker='Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} := by\n'
body=draft.split(marker,1)[1].split('\n\nend IGBlueprint',1)[0]
assert draft.replace(imports,'',1).replace(marker+body,marker+'  sorry',1)==old
p.write_text(draft)
# One downstream Lib use of the frozen lexical name. Its elaborated name
# and type are identical to the original field notation in Lean's old parser.
p=Path('IGBlueprint/Lib/N29_1Fresh.lean'); old=p.read_text()
assert old.count('(sheetAt b N).over (sheetWin b)')==1
p.write_text(old.replace('(sheetAt b N).over (sheetWin b)','(sheetAt b N).«over» (sheetWin b)'))
