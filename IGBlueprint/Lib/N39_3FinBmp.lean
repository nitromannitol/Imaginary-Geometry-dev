import IGBlueprint.Lib.N39_3FinAvg
import IGBlueprint.Lib.N39_2FinAsm

/-!
# Node 39.3: averages at a point of the ring

`bump_bound`: for a point `y` of the ring off the compact set `J` there is a ball in the ring off `J`, on which the average of every test
of the ring is bounded by the energy, with the weight `lam J y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib QuantumZipper
open IGBlueprint.Lib.N39_2Fin (mem_base)

theorem natpow {ρ : ℝ} (hρ : 0 < ρ) : ∃ N : ℕ, 1 ≤ N ∧ Real.log ρ⁻¹ ≤ 2 * N ∧ ρ < 2 * (1 / 2 : ℝ) ^ N ∨ 1 ≤ ρ := by
  by_cases h1 : 1 ≤ ρ
  · exact ⟨0, Or.inr h1⟩
  push Not at h1
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hρ h1.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hl : Real.log ρ⁻¹ ≤ n + 1 := by
    have h2 : ρ⁻¹ ≤ 2 ^ (n + 1) := by
      rw [inv_le_comm₀ hρ (by positivity), ← inv_pow]
      simpa using hn1.le
    refine (Real.log_le_log (by positivity) h2).trans ?_
    rw [Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, Or.inl ⟨le_rfl, hl.trans (by norm_num), by linarith⟩⟩
  · refine ⟨n, Or.inl ⟨hn, hl.trans ?_, ?_⟩⟩
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · have : 0 < (1 / 2 : ℝ) ^ n := by positivity
      linarith

theorem zero_off {A : RingDomain} {u : ℂ → ℝ} (hu : u ∈ zeroSpace (A.base : Set ℂ)) {z : ℂ} (hz : ‖z‖ ≤ A.lo ∨ A.hi ≤ ‖z‖) : u z = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h1 := mem_base.1 (show z ∈ points A.base from hu.2.2 h)
  rcases hz with h2 | h2
  · linarith [h1.1]
  · linarith [h1.2]

theorem bump_bound (A : RingDomain) (hA : A.valid) : ∃ C : ℝ, 0 < C ∧ ∀ J : Set ℂ, IsCompact J → J.Nonempty →
    ∀ y ∈ points A.base \ J, ∃ δ : ℝ, 0 < δ ∧ closedBall y δ ⊆ points A.base \ J ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧ ENNReal.ofReal Λ ≤ lam J y ∧
      ∀ u ∈ zeroSpace (A.base : Set ℂ), avg u y δ ^ 2 ≤ C * Λ * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  obtain ⟨hlo, hlh⟩ := hA
  set R := max 1 A.hi with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRh : A.hi ≤ R := le_max_right _ _
  set C₁ := Real.log (8 * R) + |Real.log A.lo| with hC₁
  have hC₁0 : 0 ≤ C₁ := add_nonneg (Real.log_nonneg (by linarith)) (abs_nonneg _)
  have hp := pnorm_nonneg
  refine ⟨(256 + (C₁ + 5) ^ 2) * (pnorm + 1), by positivity, fun J hJ hJ0 y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := mem_base.1 hy.1
  have hy0 : 0 < ‖y‖ := hlo.trans hy1
  set d := min (‖y‖ - A.lo) (A.hi - ‖y‖) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  set ρ := infDist y J with hρ
  have hρ0 : 0 < ρ := (hJ.isClosed.notMem_iff_infDist_pos hJ0).1 hy.2
  obtain ⟨x, hxJ, hx⟩ := hJ.exists_infDist_eq_dist hJ0 y
  set δ := min d ρ / 8 with hδ
  have hδ0 : 0 < δ := by have := lt_min hd0 hρ0; positivity
  have hδd : δ ≤ d / 8 := by rw [hδ]; gcongr; exact min_le_left _ _
  have hδρ : δ ≤ ρ / 8 := by rw [hδ]; gcongr; exact min_le_right _ _
  refine ⟨δ, hδ0, fun w hw => ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le w y
    have h2 := norm_sub_norm_le y w
    rw [norm_sub_rev y w] at h2
    refine ⟨mem_base.2 ⟨by linarith [min_le_left (‖y‖ - A.lo) (A.hi - ‖y‖)], by linarith [min_le_right (‖y‖ - A.lo) (A.hi - ‖y‖)]⟩,
      fun hwJ => ?_⟩
    have h3 := infDist_le_dist_of_mem (x := y) hwJ
    rw [dist_eq_norm, norm_sub_rev] at h3
    linarith
  by_cases hcase : d ≤ ρ ∧ d ≤ A.lo
  · -- near the circle
    have hδe : δ = d / 8 := by rw [hδ, min_eq_left hcase.1]
    refine ⟨1, zero_le_one, by simpa using one_le_lam J y, fun u hu => ?_⟩
    have hE0 : 0 ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hkey : ∃ a : ℂ, ‖a‖ = 2 * d ∧ ∀ z ∈ ball (y + a) δ, u z = 0 := by
      have hdir : ∀ t : ℝ, ‖(t / ‖y‖) • y‖ = |t| ∧ ‖y + (t / ‖y‖) • y‖ = |‖y‖ + t| := by
        intro t
        constructor
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hy0, div_mul_cancel₀ _ hy0.ne']
        · rw [show y + (t / ‖y‖) • y = (1 + t / ‖y‖) • y by rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs]
          conv_lhs => rw [← abs_of_pos hy0, ← abs_mul]
          congr 1
          rw [abs_of_pos hy0]
          field_simp
      rcases min_cases (‖y‖ - A.lo) (A.hi - ‖y‖) with ⟨h1, -⟩ | ⟨h1, -⟩
      · refine ⟨((-(2 * d)) / ‖y‖) • y, by rw [(hdir _).1, abs_neg, abs_of_pos (by positivity)], fun z hz => zero_off hu (Or.inl ?_)⟩
        rw [mem_ball, dist_eq_norm] at hz
        have h2 := norm_sub_norm_le z (y + ((-(2 * d)) / ‖y‖) • y)
        rw [(hdir _).2] at h2
        have h3 : |‖y‖ + -(2 * d)| = A.lo - d := by
          rw [show ‖y‖ + -(2 * d) = A.lo - d by rw [← hd] at h1; linarith, abs_of_nonneg (by linarith [hcase.2])]
        rw [h3] at h2
        linarith
      · refine ⟨((2 * d) / ‖y‖) • y, by rw [(hdir _).1, abs_of_pos (by positivity)], fun z hz => zero_off hu (Or.inr ?_)⟩
        rw [mem_ball, dist_eq_norm] at hz
        have h2 := norm_sub_norm_le (y + ((2 * d) / ‖y‖) • y) z
        rw [(hdir _).2, norm_sub_rev, abs_of_pos (by positivity)] at h2
        rw [← hd] at h1
        linarith
    obtain ⟨a, ha, hz⟩ := hkey
    have h1 := avg_far (hu.1.of_le (by simp)) hu.2.1 y a hδ0 hz
    have h2 : avg u y δ ^ 2 ≤ (δ⁻¹ * √(‖a‖ ^ 2 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h2.trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ha, hδe]
    have h3 : (d / 8)⁻¹ ^ 2 * ((2 * d) ^ 2 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm) = 256 * pnorm * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
      field_simp; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ hE0
    nlinarith [sq_nonneg (C₁ + 5), mul_nonneg (sq_nonneg (C₁ + 5)) hp]
  · -- away from the circles
    have hδm : min A.lo ρ / 8 ≤ δ := by
      have h0 : min A.lo ρ ≤ d := by
        by_contra h
        push Not at h
        exact hcase ⟨h.le.trans (min_le_right _ _), h.le.trans (min_le_left _ _)⟩
      have h1 : min A.lo ρ ≤ min d ρ := le_min h0 (min_le_right _ _)
      linarith
    obtain ⟨N, hN1, hNl, hNr⟩ : ∃ N : ℕ, 1 ≤ N ∧ Real.log ρ⁻¹ ≤ 2 * N ∧ ENNReal.ofReal ((N : ℝ) ^ 2) ≤ lam J y := by
      obtain ⟨N, h | h⟩ := natpow hρ0
      · refine ⟨N, h.1, h.2.1, ?_⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h.1
        have h1 : ‖y - x‖ < (1 / 2 : ℝ) ^ n := by
          rw [← dist_eq_norm, ← hx]
          calc _ < _ := h.2.2
            _ = _ := by rw [pow_succ]; ring
        refine le_trans (le_of_eq ?_) (lam_ge hxJ h1)
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        push_cast; rfl
      · refine ⟨1, le_rfl, ?_, by simpa using one_le_lam J y⟩
        have : Real.log ρ⁻¹ ≤ 0 := Real.log_nonpos (by positivity) (inv_le_one_of_one_le₀ h)
        exact this.trans (by positivity)
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    refine ⟨(N : ℝ) ^ 2, by positivity, hNr, fun u hu => ?_⟩
    have hE0 : 0 ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hδR : δ ≤ R := by
      have : d ≤ A.hi - ‖y‖ := min_le_right _ _
      linarith
    have h1 := avg_scale (hu.1.of_le (by simp)) hu.2.1 y hδ0 hδR
    have h2 := avg_far (hu.1.of_le (by simp)) hu.2.1 y ((3 * R : ℝ) : ℂ) (s := R) (by positivity) fun z hz => zero_off hu (Or.inr (by
      rw [mem_ball, dist_eq_norm] at hz
      have h3 : ‖((3 * R : ℝ) : ℂ)‖ = 3 * R := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h4 := norm_sub_norm_le ((3 * R : ℝ) : ℂ) (((3 * R : ℝ) : ℂ) - z)
      rw [sub_sub_cancel] at h4
      have h5 : ‖((3 * R : ℝ) : ℂ) - z‖ ≤ ‖y‖ + ‖z - (y + ((3 * R : ℝ) : ℂ))‖ := by
        have := norm_add_le y (z - (y + ((3 * R : ℝ) : ℂ)))
        rw [show y + (z - (y + ((3 * R : ℝ) : ℂ))) = -(((3 * R : ℝ) : ℂ) - z) by ring, norm_neg] at this
        exact this
      linarith))
    set S := √((∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm) with hS
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have h3 : R⁻¹ * √(‖((3 * R : ℝ) : ℂ)‖ ^ 2 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm) = 3 * S := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      field_simp
      exact hS.symm
    rw [h3] at h2
    have h4 : Real.log (R / δ) ≤ C₁ + 2 * N := by
      have h5 : 0 < min A.lo ρ := lt_min hlo hρ0
      have h6 : R / δ ≤ 8 * R * (min A.lo ρ)⁻¹ := by
        rw [div_le_iff₀ hδ0]
        calc R = 8 * R * (min A.lo ρ)⁻¹ * (min A.lo ρ / 8) := by field_simp
          _ ≤ _ := by gcongr
      refine (Real.log_le_log (by positivity) h6).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), hC₁, add_assoc]
      refine add_le_add le_rfl ?_
      rcases min_cases A.lo ρ with ⟨h7, -⟩ | ⟨h7, -⟩
      · rw [h7, Real.log_inv]
        linarith [neg_abs_le (Real.log A.lo)]
      · rw [h7]; linarith [abs_nonneg (Real.log A.lo)]
    have h5 : |avg u y δ| ≤ (C₁ + 5) * N * S := by
      have h6 : |avg u y δ| ≤ |avg u y R| + |avg u y R - avg u y δ| := by
        have := abs_sub_abs_le_abs_sub (avg u y δ) (avg u y R)
        rw [abs_sub_comm] at this
        linarith
      calc |avg u y δ| ≤ 3 * S + (C₁ + 2 * N) * S := h6.trans (add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_right h4 hS0)))
        _ = (C₁ + 3 + 2 * N) * S := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hS0
          nlinarith
    calc avg u y δ ^ 2 = |avg u y δ| ^ 2 := (sq_abs _).symm
      _ ≤ ((C₁ + 5) * N * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      _ = (C₁ + 5) ^ 2 * pnorm * (N : ℝ) ^ 2 * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
          rw [mul_pow, hS, Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hE0
          nlinarith [sq_nonneg (C₁ + 5)]

end IGBlueprint.Lib.N39_3Fin
