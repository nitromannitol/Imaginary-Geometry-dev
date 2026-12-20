import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6BoundaryContinuation

/-! The two clauses of local graphs and continuation reduce to the sole
upstream launch clause of 4.1. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6Complete

open IGBlueprint IGBlueprint.Lib.N4_6

/-- Both local graphs and the boundary continuation of 4.6, with the
launch comparison of 4.1 as the only additional hypothesis. -/
theorem of_launch41 {k : ℝ} (hk : ordinary k) (h41 : Launch41 k) (s : Side) {v : ℝ} (hv : -2 < v) :
    (∀ N : Nest, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s) ∧
    (∀ (C : Cap) (A B : BankView), C.valid → A.good C v s → B.good C v s →
      (∀ x ∈ Ioo C.l C.r, ∃ l,
        Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l)) →
      ∀ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J →
        J.map Prod.fst ≪ paired k A.w → J.map Prod.snd ≪ paired k B.w →
        ∀ᵐ p ∂J, A.read C k p.1.2 = B.read C k p.2.2 →
          BankView.agreesPast C A B p.1.1 p.2.1) :=
  ⟨IGBlueprint.Lib.N4_6RestartFamily.clause_one hk.1 h41 s hv,
    IGBlueprint.Lib.N4_6BoundaryContinuation.clause_two hk h41 s hv⟩

end IGBlueprint.Lib.N4_6Complete
