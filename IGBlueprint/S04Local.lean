import IGBlueprint.Restart
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_6Complete

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 4.1. The two experiments use the same Borel function on a buffered
cap, also after an avoided test perturbation. For a corridor take V and m
to be the actual conditional domain and harmonic mean in each fiber. -/
theorem n4_1 (q : ℝ) (hq : 0 < q) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) := by
  exact Lib.N4_1.n4_1_of hq (fun N A B hN hA hB hAB =>
    Lib.N4_1.experiment_equiv_actual_record hq hN hA hB hAB) (Lib.N4_1.corridor_clause q)

/-- 4.6. Local graphs and continuation. The comparison is on arbitrary joint
versions with the individual laws absolutely continuous. In particular no
independence, joint absolute continuity or common stopping time is needed.
The point of the comparison in agreesPast may be an accumulation point. -/
theorem n4_6 (k : ℝ) (hk : ordinary k) (s : Side) (v : ℝ) (hv : -2 < v) :
    (∀ N : Nest, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s) ∧
    (∀ (C : Cap) (A B : BankView), C.valid → A.good C v s → B.good C v s →
      (∀ x ∈ Ioo C.l C.r, ∃ l,
        Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l)) →
      ∀ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J →
        J.map Prod.fst ≪ paired k A.w → J.map Prod.snd ≪ paired k B.w →
        ∀ᵐ p ∂J, A.read C k p.1.2 = B.read C k p.2.2 →
          BankView.agreesPast C A B p.1.1 p.2.1) := by
  exact Lib.N4_6Complete.of_launch41 hk (n4_1 k hk.1).1 s hv

end IGBlueprint
