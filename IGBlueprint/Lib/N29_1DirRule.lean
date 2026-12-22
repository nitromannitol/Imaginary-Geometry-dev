import IGBlueprint.Lib.N29_1Dir
import IGBlueprint.Lib.N29_1FreshRule

/-!
# Node 29.1, item 1: one crossing direction, almost surely

The almost sure forms of `N29_1Dir`, which use the rule of 27.5.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- **One direction per pair.** Almost surely, the fresh crossings without shared incoming arc of
the projections of `a i` and `b j` all have one side. -/
theorem ae_same_direction {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t s' t' : ℝ, ∀ e e' : Side,
      let A := (Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0
      let B := (Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s' =
        (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t' →
      A.fresh s → B.fresh t → A.fresh s' → B.fresh t' →
      ¬ A.sameIn B s t → ¬ A.sameIn B s' t' →
      A.crossesAt B s t e → A.crossesAt B s' t' e' → e = e' := by
  filter_upwards [ae_localRule hp hq hg] with x hx
  intro i j s t s' t' e e' A B hst hst' hfa hfb hfa' hfb' hsm hsm' hc hc'
  obtain ⟨O, F, hR⟩ := hx i j s t hst hfa hfb
  obtain ⟨O', F', hR'⟩ := hx i j s' t' hst' hfa' hfb'
  obtain ⟨m, hm⟩ := crossing_window hR hsm hc
  obtain ⟨m', hm'⟩ := crossing_window hR' hsm' hc'
  exact same_direction hm hm'

/-- **Betweenness from the remaining contact statements.** Fresh contacts are handled by 27.5.
What is left: local one-sidedness at non-fresh contacts, no projected crossing, no matched
continuation, and no run-along. -/
theorem ae_between_of_rule {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ)
    (hnf : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      (¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).fresh s ∨
        ¬ ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0).fresh t) →
      ∃ e, ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).onSide
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t e)
    (hcr : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ, ∀ e : Side,
      ¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).crossesAt
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t e)
    (hmo : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      ¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).matchedOut
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) p.q s t)
    (harc : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc t₁ t₂ ⊆
        range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) :
    ∀ᵐ x ∂P, ∀ j : ℤ, ∃ i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
        closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) (i + 1)).pos) := by
  refine ae_between_of_contacts hp hq hg ?_ harc
  filter_upwards [ae_localRule hp hq hg, hnf, hcr, hmo] with x hR hn hc hm
  intro i j s t hst
  by_cases hf : ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).fresh s ∧
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0).fresh t
  · obtain ⟨O, F, hL⟩ := hR i j s t hst hf.1 hf.2
    exact onSide_of_localRule hL (hc i j s t) (hm i j s t)
  · exact hn i j s t hst (not_and_or.1 hf)

end IGBlueprint.Lib.N29_1
