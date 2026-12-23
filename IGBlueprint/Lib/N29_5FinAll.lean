import IGBlueprint.Lib.N29_5FinProb

/-! # Node 29.5 from nodes 21.2, 29.1 and 29.2

The three hypotheses are the exact frozen statements. Node 21.2 is used only for the existence of an
entrance, which is needed to carry node 29.1 from the basic interval to all angles. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_5Fin

/-- **Node 29.5 from the exact statements of nodes 21.2, 29.1 and 29.2.** -/
theorem n29_5_of_entrance
    (h21_2 : ∀ p : Seed, p.good → (∃! ν : Measure (WPField p.r), IsWPField ν) ∧ ∃ J, IsEntrance p J)
    (h29_1 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → 0 ≤ θ 0 → θ 0 < θ 1 → θ 1 < p.r/p.σ →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        let A := (a 0).project 0
        let B := (b 0).project 0
        A.crossPairs B = ∅ ∧ ¬A.sharedAny B ∧
        (∀ i j, (a i).line ∧ (b j).line ∧ (a i).crossPairs (b j) = ∅) ∧
        ∀ j, ∃ i, (a i).between (b j) (a (i+1)))
    (h29_2 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        (a 0).between (b 0) (a 1))
    {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P,
      let a := sheets p (θ 0) (γ x 0)
      let b := sheets p (θ 1) (γ x 1)
      logPartition (a 0) (b 0) (a 1) := by
  filter_upwards [ae_lines h29_1 hp hk (h21_2 p hp).2 hg hd, h29_2 p P θ h γ hp hk hg hd] with x hl hb
  exact logPartition_of_lines hl hb

end IGBlueprint.Lib.N29_5Fin
