import IGBlueprint.Lib.N29_1Fresh

/-!
# Node 29.1, item 1: one crossing direction per pair of lifts

At a fresh contact without a shared incoming arc, the rule of 27.5 places every crossing in
direction `e` in the window `e.sign * d ∈ (-πχ, 0)`, where `d` is the offset difference modulo
`period k = 2πχ` (`crossing_window`). Two such windows of opposite sign would put a nonzero
multiple of `2πχ` strictly between `0` and `2πχ`. So all fresh crossings of one pair of lifts
have one direction (`same_direction`, `ae_same_direction`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The window of a crossing, from the rule of 27.5. -/
theorem crossing_window {k : ℝ} {T : GatePair → Set HField} {O : Window} {F : Fld O}
    {A B : Passage} {s t : ℝ} {e : Side} (hR : LocalRule k T F A B s t)
    (hsame : ¬ A.sameIn B s t) (hc : A.crossesAt B s t e) :
    ∃ m : ℤ, e.sign * (B.offset - A.offset + m * period k) ∈ Ioo (-Real.pi * chi k) 0 := by
  obtain ⟨-, hrule⟩ := hR.2.1 hsame
  obtain ⟨-, hall, hcr⟩ := hrule
  obtain ⟨d, hsd, hd⟩ := hcr e hc
  obtain ⟨-, ⟨m, hm⟩, -⟩ := hall e d hsd
  exact ⟨m, by rw [← hm]; exact hd⟩

/-- Two crossing windows for one offset difference have the same side. -/
theorem same_direction {k c : ℝ} {e₁ e₂ : Side} {m₁ m₂ : ℤ}
    (h1 : e₁.sign * (c + m₁ * period k) ∈ Ioo (-Real.pi * chi k) 0)
    (h2 : e₂.sign * (c + m₂ * period k) ∈ Ioo (-Real.pi * chi k) 0) : e₁ = e₂ := by
  have key : ∀ m₁ m₂ : ℤ, c + m₁ * period k ∈ Ioo (-Real.pi * chi k) 0 →
      -(c + m₂ * period k) ∈ Ioo (-Real.pi * chi k) 0 → 0 < m₂ - m₁ ∧ m₂ - m₁ < 1 := by
    intro m₁ m₂ h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    set u := Real.pi * chi k
    have hu : 0 < u := by linarith
    have hP : period k = 2 * u := by unfold period; ring
    rw [hP] at h1a h1b h2a h2b
    have hlo : 0 < ((m₂ - m₁ : ℤ) : ℝ) * (2 * u) := by push_cast; linarith
    have hhi : ((m₂ - m₁ : ℤ) : ℝ) * (2 * u) < 2 * u := by push_cast; linarith
    have hpos : (0 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := pos_of_mul_pos_left hlo (by linarith)
    have hlt : ((m₂ - m₁ : ℤ) : ℝ) < 1 := by
      by_contra hge
      push Not at hge
      nlinarith
    exact ⟨by exact_mod_cast hpos, by exact_mod_cast hlt⟩
  cases e₁ <;> cases e₂
  · rfl
  · have := key m₂ m₁ (by simpa [Side.sign] using h2) (by simpa [Side.sign] using h1)
    omega
  · have := key m₁ m₂ (by simpa [Side.sign] using h1) (by simpa [Side.sign] using h2)
    omega
  · rfl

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
