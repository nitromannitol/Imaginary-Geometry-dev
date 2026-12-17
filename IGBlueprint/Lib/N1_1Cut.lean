import IGBlueprint.Lib.MathlibAll

/-!
# Node 1.1, step 1: the clock-level cut times are left-dense

The stop `clockStop ℓ` (Lib/N1_1Stop) cuts at time `τ = ℓ / L` of the constant-clock
representative, `L` the total clock. In the time of `cf` (Lib/N1_1Curve, `u ↦ u/(1+u)`) this is
`r = τ/(1-τ)`. For rational `0 < ℓ < L` these times are dense from the left in `[0, ∞)`
(`exists_cut_near`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N1_1

/-- **Left density of the cut times.** -/
theorem exists_cut_near {L : ℝ} (hL : 0 < L) {s : ℝ} (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 ≤ r ∧ r ≤ s ∧ s - r ≤ δ ∧
      (r = 0 ∨ ∃ ℓ : ℚ, 0 < (ℓ : ℝ) ∧ (ℓ : ℝ) < L ∧ r = (ℓ / L) / (1 - ℓ / L)) := by
  by_cases hsδ : s ≤ δ
  · exact ⟨0, le_rfl, hs, by linarith, Or.inl rfl⟩
  push_neg at hsδ
  set a := (s - δ) / (1 + (s - δ)) with ha
  set b := s / (1 + s) with hb
  have hsd : 0 < s - δ := by linarith
  have ha0 : 0 < a := div_pos hsd (by linarith)
  have hab : a < b := by
    rw [ha, hb, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hb1 : b < 1 := by
    rw [hb, div_lt_one (by linarith)]
    linarith
  obtain ⟨ℓ, h1, h2⟩ := exists_rat_btwn (mul_lt_mul_of_pos_left hab hL)
  have hτa : a < ℓ / L := by rw [lt_div_iff₀ hL, mul_comm]; exact h1
  have hτb : ℓ / L < b := by rw [div_lt_iff₀ hL, mul_comm]; exact h2
  set τ := (ℓ : ℝ) / L with hτ
  have hτ1 : τ < 1 := hτb.trans hb1
  have h1τ : 0 < 1 - τ := by linarith
  have hℓ0 : 0 < (ℓ : ℝ) := by
    have : 0 < τ := ha0.trans hτa
    rw [hτ] at this
    exact (div_pos_iff_of_pos_right hL).1 this
  have hℓL : (ℓ : ℝ) < L := by
    have : τ < 1 := hτ1
    rw [hτ, div_lt_one hL] at this
    exact this
  -- `τ < b` gives `r < s`, `a < τ` gives `s - δ < r`
  have hrs : τ / (1 - τ) < s := by
    rw [div_lt_iff₀ h1τ]
    rw [hb, lt_div_iff₀ (by linarith)] at hτb
    linarith
  have hrsd : s - δ < τ / (1 - τ) := by
    rw [lt_div_iff₀ h1τ]
    rw [ha, div_lt_iff₀ (by linarith)] at hτa
    linarith
  refine ⟨τ / (1 - τ), div_nonneg (ha0.trans hτa).le h1τ.le, hrs.le, by linarith,
    Or.inr ⟨ℓ, hℓ0, hℓL, rfl⟩⟩

end IGBlueprint.Lib.N1_1
