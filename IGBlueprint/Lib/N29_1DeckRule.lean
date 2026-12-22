import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N29_1DirRule

/-!
# Node 29.1: betweenness from the node's crossing clause

This combines `N29_1Deck` with the rule of 27.5.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- **Betweenness**, with the crossing hypothesis in the node's own form. -/
theorem ae_between_of_rule' {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ)
    (hnf : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      (¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).fresh s ∨
        ¬ ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0).fresh t) →
      ∃ e, ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).onSide
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t e)
    (hcr : ∀ᵐ x ∂P, ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).crossPairs
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0) = ∅)
    (hmo : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      ¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).matchedOut
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) p.q s t)
    (harc : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc t₁ t₂ ⊆
        range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) :
    ∀ᵐ x ∂P, ∀ j : ℤ, ∃ i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
        closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) (i + 1)).pos) :=
  ae_between_of_rule hp hq hg hnf
    (by filter_upwards [hcr] with x hx using not_crossesAt_of_crossPairs hx) hmo harc

end IGBlueprint.Lib.N29_1
