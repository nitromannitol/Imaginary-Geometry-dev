import MoT.S06P4A

/-!
# Piece P4: Harnack and the uniform lower mass
-/

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory InnerProductSpace
open scoped Real ENNReal

namespace MoT.S06P4

/-- Every point of the closed band has a translate with `0 ≤ y ≤ 2π`. -/
theorem exists_translate (z : ℂ) : ∃ n : ℤ, (z + (n * (2 * π) : ℝ) * Complex.I).im ∈ Icc 0 (2 * π) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.im 0
  refine ⟨n, ?_⟩
  simp only [zsmul_eq_mul, zero_add] at hn
  simpa using Ico_subset_Icc_self hn

/-- Mean zero gives a point of the middle circle with `u ≥ 0`. -/
theorem exists_nonneg {u : ℂ → ℝ} (hu : HarmonicOnNhd u cBand)
    (hm : (∫ y in (0 : ℝ)..2 * π, u ((3 / 2 : ℝ) + y * Complex.I)) = 0) : ∃ z : ℂ, z.re = 3 / 2 ∧ 0 ≤ u z := by
  by_contra! h
  have hc : Continuous fun y : ℝ => -u ((3 / 2 : ℝ) + y * Complex.I) := by
    refine (hu.continuousOn.comp_continuous (by fun_prop) fun y => ?_).neg
    simp [cBand]; norm_num
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 0 (2 * π))
    (fun y _ => neg_pos.2 (h ((3 / 2 : ℝ) + y * Complex.I) (by simp))) Real.two_pi_pos
  rw [intervalIntegral.integral_neg, hm] at this
  simp at this

/-- The two cases of the text: there is a ball inside the open band on which `u ≥ -8` (radius `1/8`) or `u ≥ 1/(20 s)` (radius `s`). -/
theorem exists_ball {u : ℂ → ℝ} (hu : HarmonicOnNhd u cBand) (hp : ∀ z ∈ cBand, u (z + (2 * π : ℝ) * Complex.I) = u z)
    (hm : (∫ y in (0 : ℝ)..2 * π, u ((3 / 2 : ℝ) + y * Complex.I)) = 0) :
    ∃ z ∈ cBand, ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 8 ∧ 1 + s ≤ z.re ∧ z.re + s ≤ 2 ∧
      ((s = 1 / 8 ∧ ∀ w ∈ ball z s, -8 ≤ u w) ∨ ∀ w ∈ ball z s, 1 / (20 * s) ≤ u w) := by
  have hre : ∀ {z w : ℂ} {r : ℝ}, w ∈ closedBall z r → |w.re - z.re| ≤ r := fun h => by
    simpa using (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 h)
  -- the maximum of `l u₊`
  set g : ℂ → ℝ := fun z => min (z.re - 1) (2 - z.re) * max (u z) 0 with hg
  have hKs : Icc (1 : ℝ) 2 ×ℂ Icc 0 (2 * π) ⊆ cBand := fun z hz => hz.1
  have hgc : ContinuousOn g (Icc (1 : ℝ) 2 ×ℂ Icc 0 (2 * π)) := by
    have := hu.continuousOn.mono hKs
    fun_prop
  obtain ⟨z, hzK, hz⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
    ⟨1, by simp [Complex.mem_reProdIm, Real.pi_pos.le]⟩ hgc
  have hmax : ∀ w ∈ cBand, g w ≤ g z := by
    intro w hw
    obtain ⟨n, hn⟩ := exists_translate w
    have hrw : (w + (n * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
    have h := hz (show w + (n * (2 * π) : ℝ) * Complex.I ∈ Icc (1 : ℝ) 2 ×ℂ Icc 0 (2 * π) from ⟨by
      show (w + (n * (2 * π) : ℝ) * Complex.I).re ∈ Icc (1 : ℝ) 2
      rw [hrw]; exact hw, hn⟩)
    simp only [hg, mem_ofPred_eq, hrw, periodic_int hp n w hw] at h
    exact h
  have hzb := hKs hzK
  rcases le_or_gt (g z) 1 with h1 | h1
  · -- the maximum is at most one
    obtain ⟨c, hc, hc0⟩ := exists_nonneg hu hm
    have hsub : closedBall c (1 / 4) ⊆ cBand := fun w hw => by
      have := abs_le.1 (hre hw)
      exact ⟨by linarith, by linarith⟩
    have h4 : ∀ w ∈ closedBall c (1 / 4), u w ≤ 4 := by
      intro w hw
      have h := (hmax w (hsub hw)).trans h1
      have ha := abs_le.1 (hre hw)
      have hl : 1 / 4 ≤ min (w.re - 1) (2 - w.re) := le_min (by linarith) (by linarith)
      have h0 : 0 ≤ max (u w) 0 := le_max_right _ _
      have h2 : 1 / 4 * max (u w) 0 ≤ 1 := (mul_le_mul_of_nonneg_right hl h0).trans h
      linarith [le_max_left (u w) 0]
    refine ⟨c, hsub (mem_closedBall_self (by norm_num)), 1 / 8, by norm_num, le_rfl, by linarith, by linarith,
      Or.inl ⟨rfl, fun w hw => ?_⟩⟩
    have := sub_le_of_le (q := 3) (hu.mono hsub) h4 (by norm_num) (by norm_num) (by norm_num) hw
    linarith
  · -- a large value
    set l := min (z.re - 1) (2 - z.re) with hl
    have hl0 : 0 ≤ l := le_min (sub_nonneg.2 hzb.1) (sub_nonneg.2 hzb.2)
    have hgz : g z = l * max (u z) 0 := rfl
    have hlp : 0 < l := hl0.lt_of_ne fun h => by rw [hgz, ← h, zero_mul] at h1; linarith
    have hv : 0 < u z := by
      by_contra hv
      rw [hgz, max_eq_right (not_lt.1 hv), mul_zero] at h1; linarith
    rw [hgz, max_eq_left hv.le] at h1
    have hl1 : l ≤ z.re - 1 := min_le_left _ _
    have hl2 : l ≤ 2 - z.re := min_le_right _ _
    have hsub : closedBall z (l / 2) ⊆ cBand := fun w hw => by
      have := abs_le.1 (hre hw)
      exact ⟨by linarith, by linarith⟩
    have h2 : ∀ w ∈ closedBall z (l / 2), u w ≤ 2 * u z := by
      intro w hw
      have h := hmax w (hsub hw)
      rw [hgz, max_eq_left hv.le] at h
      have ha := abs_le.1 (hre hw)
      have hlw : l / 2 ≤ min (w.re - 1) (2 - w.re) := le_min (by linarith) (by linarith)
      have h3 : l / 2 * max (u w) 0 ≤ l * u z := (mul_le_mul_of_nonneg_right hlw (le_max_right _ _)).trans h
      have h4 : max (u w) 0 ≤ 2 * u z := le_of_mul_le_mul_left (by linarith) (half_pos hlp)
      exact (le_max_left _ _).trans h4
    refine ⟨z, hzb, l / 10, by linarith, by linarith, by linarith, by linarith, Or.inr fun w hw => ?_⟩
    have h := sub_le_of_le (q := 3 / 2) (hu.mono hsub) h2 (by linarith) (by linarith) (by linarith) hw
    have h5 : 1 / (20 * (l / 10)) ≤ u z / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith

/-- **P4.** For `γ > 0` there is `b₀ > 0`, depending on `γ` only, such that for every `u` harmonic near the closed band
`[1,2] × ℝ/2πℤ` with mean zero on the circle `x = 3/2`, every `Z` and every measure `μ` which gives each ball of the cylinder with
center in the closed band and radius `s ≤ 1/8` mass at least `Z s^11`, the integral of `e^{γu}` over the open band is `≥ b₀ Z`. -/
theorem harnack_mass (γ : ℝ) (hγ : 0 < γ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ (u : ℂ → ℝ) (μ : Measure ℂ) (Z : ℝ),
      HarmonicOnNhd u cBand →
      (∀ z ∈ cBand, u (z + (2 * π : ℝ) * Complex.I) = u z) →
      (∫ y in (0 : ℝ)..2 * π, u ((3 / 2 : ℝ) + y * Complex.I)) = 0 →
      (∀ z ∈ cBand, ∀ s : ℝ, 0 < s → s ≤ 1 / 8 → ENNReal.ofReal (Z * s ^ 11) ≤ μ (cylBall z s)) →
      ENNReal.ofReal (b₀ * Z) ≤ ∫⁻ z in oBand, ENNReal.ofReal (Real.exp (γ * u z)) ∂μ := by
  refine ⟨min (Real.exp (γ * (-8)) * (1 / 8) ^ 11) ((γ / 20) ^ 11 / (Nat.factorial 11 : ℝ)), by positivity, ?_⟩
  intro u μ Z hu hp hm hμ
  obtain ⟨z, hz, s, hs, hs8, h1, h2, h⟩ := exists_ball hu hp hm
  rcases h with ⟨rfl, h⟩ | h
  · exact mass_ball hγ (by positivity) hp h1 h2 h (hμ z hz _ hs hs8) (min_le_left _ _)
  · refine mass_ball hγ (by positivity) hp h1 h2 h (hμ z hz s hs hs8) ((min_le_right _ _).trans ?_)
    have hx := Real.pow_div_factorial_le_exp (x := γ * (1 / (20 * s))) (by positivity) 11
    calc (γ / 20) ^ 11 / (Nat.factorial 11 : ℝ) = (γ * (1 / (20 * s))) ^ 11 / (Nat.factorial 11 : ℝ) * s ^ 11 := by
          field_simp
      _ ≤ _ := by gcongr

end MoT.S06P4
