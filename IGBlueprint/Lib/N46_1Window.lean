import IGBlueprint.Chordal

/-! 46.1, the arithmetic of the wall merger: for `8 <= K` the only multiple of the period in the hit window
`(-pi chi, 2 lambda - pi chi)` of `dual K` is zero, so two rays of equal height mod the period that meet must
merge. -/

set_option autoImplicit false
noncomputable section

open Set Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

theorem period_window {K : ℝ} (hK : 8 ≤ K) (m : ℤ)
    (h : period (dual K) * m ∈ Ioo (-π * chi (dual K)) (2 * lam (dual K) - π * chi (dual K))) :
    m = 0 := by
  have hq0 : 0 < dual K := div_pos (by norm_num) (by linarith)
  have hq2 : dual K ≤ 2 := by
    unfold dual
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hs : 0 < √(dual K) := Real.sqrt_pos.2 hq0
  have hs2 : √(dual K) ^ 2 = dual K := Real.sq_sqrt hq0.le
  have hchi : chi (dual K) = 2 / √(dual K) - √(dual K) / 2 := rfl
  have hlam : lam (dual K) = π / √(dual K) := rfl
  have h3 : 2 / √(dual K) ≤ 3 * chi (dual K) := by
    have : 3 * chi (dual K) - 2 / √(dual K) = (8 - 3 * √(dual K) ^ 2) / (2 * √(dual K)) := by
      rw [hchi]
      field_simp
      ring
    have h0 : 0 ≤ (8 - 3 * √(dual K) ^ 2) / (2 * √(dual K)) :=
      div_nonneg (by rw [hs2]; linarith) (by positivity)
    linarith
  have hc : 0 < chi (dual K) := by
    have : 0 < 2 / √(dual K) := div_pos two_pos hs
    linarith
  have hpc : 0 < π * chi (dual K) := mul_pos pi_pos hc
  have htop : 2 * lam (dual K) - π * chi (dual K) ≤ 2 * π * chi (dual K) := by
    have h4 := mul_le_mul_of_nonneg_left h3 pi_pos.le
    have e : π * (2 / √(dual K)) = 2 * lam (dual K) := by rw [hlam]; ring
    rw [e] at h4
    linarith
  obtain ⟨h1, h2⟩ := h
  unfold period at h1 h2
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * π * chi (dual K) by linarith)]
  · exact hm
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * π * chi (dual K) by linarith)]

end IGBlueprint.Lib.N46_1
