import IGBlueprint.S29LiftsData
import IGBlueprint.S28GraphData

/-! The statement of node 29.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 29.1. -/
abbrev n29_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ),
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      let A := (a 0).project 0
      let B := (b 0).project 0
      A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
      (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
      ∀ j, ∃ i, (a i).between (b j) (a (i+1))

end IGBlueprint.Lib.Stm
