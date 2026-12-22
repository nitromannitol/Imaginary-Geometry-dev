import IGBlueprint.Lib.N29_1Fresh

/-!
# Node 29.1, item 1: one crossing direction per pair of lifts

At a fresh contact without a shared incoming arc, the rule of 27.5 places every crossing in
direction `e` in the window `e.sign * d ∈ (-πχ, 0)`, where `d` is the offset difference modulo
`period k = 2πχ` (`crossing_window`). Two such windows of opposite sign would put a nonzero
multiple of `2πχ` strictly between `0` and `2πχ`. So all fresh crossings of one pair of lifts
have one direction (`same_direction`, and `ae_same_direction` in `N29_1DirRule`).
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

end IGBlueprint.Lib.N29_1
