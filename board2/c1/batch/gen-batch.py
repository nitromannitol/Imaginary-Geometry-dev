"""Generate a C1 batch dir: hashes.txt, modules.txt, Audit<mod>.lean, AuditRoot.lean.
Usage (from the worktree): python3 gen-batch.py <batch dir> <Mod1> <Mod2> ..."""
import re,sys,os,hashlib,glob,subprocess
d=sys.argv[1]; mods=sys.argv[2:]
os.makedirs(d,exist_ok=True)
for f in glob.glob(os.path.join(d,'Audit*.lean')): os.remove(f)
decl_re=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)',re.M)
open(os.path.join(d,'modules.txt'),'w').write('\n'.join(mods)+'\n')
# hash every untracked/modified Lean source in the tree (the immutable source manifest)
files=subprocess.check_output(['git','ls-files','--others','--modified','--exclude-standard','--','IGBlueprint'],text=True).split()
files=sorted(set(f for f in files if f.endswith('.lean')))
with open(os.path.join(d,'hashes.txt'),'w') as h:
    for f in files:
        h.write(hashlib.sha256(open(f,'rb').read()).hexdigest()+'  '+f+'\n')
n=0
for m in mods:
    s=open(f'IGBlueprint/Lib/{m}.lean').read()
    ns=re.search(r'^namespace\s+(\S+)',s,re.M).group(1)
    lines=[f'import IGBlueprint.Lib.{m}','']+[f'#print axioms {ns}.{x.group(2)}' for x in decl_re.finditer(s)]
    n+=len(lines)-2
    open(os.path.join(d,f'Audit{m}.lean'),'w').write('\n'.join(lines)+'\n')
if 'N6_3Root' in mods:
    root='''import IGBlueprint.S06
import IGBlueprint.S03
import IGBlueprint.Lib.N6_3Root
import IGBlueprint.Lib.N4_5Completed

/-- The completed-pocket premise is exactly the lead's Q010 lemma. -/
example : IGBlueprint.Lib.N6_3PocketRecords.CompletedPocketLaw :=
  fun _ _ hk hw => IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket hk hw

/-- The proposed S06 root body, against the frozen statement of n6_3. -/
theorem n6_3_root_check (k : ℝ) (w : IGBlueprint.Word) (hk : IGBlueprint.flowing k) (hw : w.legal) :
    IGBlueprint.EndTrivial (IGBlueprint.chordal k w) ∧
      IGBlueprint.CommonGerm (IGBlueprint.twoEnds (IGBlueprint.chordal k w))
        (IGBlueprint.endReference k w) :=
  IGBlueprint.Lib.N6_3Root.n6_3_of_completed
    (fun _ _ hk hw => IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket hk hw)
    (fun q hq => (IGBlueprint.n6_1 q hq).1) (fun k a b hk ha hb => IGBlueprint.n3_2 k a b hk ha hb)
    k w hk hw

#print axioms n6_3_root_check

/-- Same type as the frozen n6_3. -/
example : type_of% @IGBlueprint.n6_3 = type_of% @n6_3_root_check := rfl
'''
    open(os.path.join(d,'AuditRoot.lean'),'w').write(root)
if 'N23_1Root' in mods:
    stmt=open('IGBlueprint/S23.lean').read().split('\n')
    i=next(k for k,l in enumerate(stmt) if l.startswith('theorem n23_1 '))
    j=next(k for k in range(i,len(stmt)) if stmt[k].rstrip().endswith(':= by'))
    body='\n'.join(stmt[i:j+1]).replace('theorem n23_1 ','theorem n23_1_root_check ',1)
    r23='''import IGBlueprint.S23
import IGBlueprint.Lib.N23_1Root

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- The proposed S23 root body, typed with the literal frozen statement of n23_1 (copied verbatim
from IGBlueprint/S23.lean); the premise is the uniqueness clause of the original n22_1. -/
'''+body+'''
  exact Lib.N23_1.n23_1_of_exitWitness p hp hq
    (Lib.N22_1.exitWitness_of_unique p hp fun U V m hU hV => ((n22_1 p U m hp hU).1 V hV).1)

/-- Same type as the frozen n23_1. -/
example : type_of% @IGBlueprint.n23_1 = type_of% @n23_1_root_check := rfl

-- Expected: sorryAx enters only through the still-open frozen n22_1 premise.
#print axioms n23_1_root_check

end IGBlueprint
'''
    open(os.path.join(d,'AuditRoot23.lean'),'w').write(r23)
if 'N23_1Strict' in mods:
    stmt=open('IGBlueprint/S23.lean').read().split('\n')
    i=next(k for k,l in enumerate(stmt) if l.startswith('theorem n23_1 '))
    j=next(k for k in range(i,len(stmt)) if stmt[k].rstrip().endswith(':= by'))
    body='\n'.join(stmt[i:j+1]).replace('theorem n23_1 ','theorem n23_1_strict_root_check ',1)
    rs='''import IGBlueprint.S23
import IGBlueprint.Lib.N23_1Strict

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- The proposed strict S23 root body, typed with the literal frozen statement of n23_1. -/
'''+body+'''
  exact Lib.N23_1.n23_1_of_exitWitness p hp hq (Lib.N22_1.exitWitness p hp)

/-- Same type as the frozen n23_1. -/
example : type_of% @IGBlueprint.n23_1 = type_of% @n23_1_strict_root_check := rfl

-- Expected: [propext, Classical.choice, Quot.sound].
#print axioms n23_1_strict_root_check

end IGBlueprint
'''
    open(os.path.join(d,'AuditRoot23Strict.lean'),'w').write(rs)
print(len(files),'hashed sources;',len(mods),'modules;',n,'axiom probes')
