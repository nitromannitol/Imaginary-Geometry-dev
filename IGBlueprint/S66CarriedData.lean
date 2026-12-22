import IGBlueprint.TransitData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Transit

def edge (j : Transit) (e : Side) (t : ℝ≥0) := j.raw.edge e (j.rawTime t)
def opening (j : Transit) (t : ℝ≥0) := j.inc (j.rawTime t)

def untouched (j : Transit) (t : ℝ≥0) :=
  let s := j.globalTime t
  let L := j.edge .left t
  let R := j.edge .right t
  let I := j.opening t '' (realPt '' Ioo L R)
  L < R ∧ I ⊆ unitCircle ∧
    ∀ i : j.d.a.Idx, cpt (j.d.r.V i.val s + j.d.a.offset i) ∉ I

end Transit

end IGBlueprint
