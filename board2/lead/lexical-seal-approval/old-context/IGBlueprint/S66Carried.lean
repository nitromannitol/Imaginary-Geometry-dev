import IGBlueprint.Transit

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

/-- 66.2. There is no upper cut at fusion for the local capacity
time. Only the entrance has to precede the global fusion. -/
theorem n66_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ C F,
      let j := Transit.mk (fusedAt K w g u) C F
      j.valid → j.globalTime 0 < j.d.time → ∀ t > 0, j.untouched t := by
  sorry

end IGBlueprint
