import IGBlueprint.S29LiftsData
import IGBlueprint.S28GraphData
import IGBlueprint.Lib.N29_1SublinearOrdering
import IGBlueprint.Lib.N29_2CalibratedOrdering

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)

/-- 29.1. The coefficient p.b of the logarithmic insertion is unrestricted. -/
theorem n29_1 (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      let A := (a 0).project 0
      let B := (b 0).project 0
      A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
      (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
      ∀ j, ∃ i, (a i).between (b j) (a (i+1)) := by
  exact Lib.N29_1.ae_ordering_of_sublinear hp hk hg ha hb hc

/-- 29.2. The section in Background.plane is taken only once,
before the two distinct angle shifts. -/
theorem n29_2 (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      (a 0).between (b 0) (a 1) := by
  exact Lib.N29_2.ae_indexed_ordering hp hk hg hd

end IGBlueprint
