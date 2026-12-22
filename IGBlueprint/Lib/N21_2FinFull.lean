import IGBlueprint.Lib.N21_2Fin
import IGBlueprint.Lib.N21_1Final

/-! # Node 21.2 without hypotheses

The proof of node 21.1 in `N21_1Final` gives the only input of `n21_2_of`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

/-- **Node 21.2.** -/
theorem n21_2 (p : Seed) (hp : p.good) :
    (∃! ν : Measure (WPField p.r), IsWPField ν) ∧
    ∃ J : Measure (PlanePair p), Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
      (∀ᵐ x ∂J, x.1.canonical) ∧
      ∃ L, DiskKernels p.q p.b p.C L ∧
        ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
          Given J (fun x => x.1.record p.ρ (τ x.1))
            (fun x => (x.1.inward (τ x.1), x.1.rechart p (τ x.1) x.2))
            (fun z => (L z.2.2).map fun x : DiskPair => (x.1, reduceField p.r (restrictField punctured x.2))) :=
  n21_2_of N21_1Final.n21_1 p hp

end IGBlueprint.Lib.N21_2Fin
