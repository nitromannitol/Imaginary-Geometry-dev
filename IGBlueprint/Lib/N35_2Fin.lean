import IGBlueprint.Lib.N35_2FinLast

/-!
# Node 35.2: global radial word and final fusion

`n35_2_of` is the frozen statement of 35.2. It uses no open input: node 21.1 is the proved theorem
`N21_1Final.n21_1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint

/-- **Node 35.2.** `b` is arbitrary; the angular drift is `√K b`. -/
theorem n35_2_of (K b C : ℝ) (a : CircleWord) (hK : 0 < K)
    (ha : a.legal) (hc : -2 < a.total) :
    (∀ᵐ r ∂radial K (b/Real.sqrt K) a,
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) ∧
    (a.total < K/2-2 → lastFusion K b C a) :=
  ⟨clause_one hK ha hc, last_fusion hK ha hc⟩

end IGBlueprint.Lib.N35_2Fin
