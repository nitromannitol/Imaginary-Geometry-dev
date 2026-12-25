import MoT.S06O1A

/-!
# O1: distortion in a strip (text Lemma 6.1, first part of the proof)
-/

set_option autoImplicit false
noncomputable section

open Set Metric IGBlueprint QuantumZipper.CA.Koebe
open scoped Real

namespace MoT.S06O1

/-- **Distortion in a strip.** Let `F` be a conformal map of the strip `S = ℝ × (0, π)` onto
`C = F(S) ≠ ℂ` (simply connected of itself, as the image of `S`). Then there is a constant `K = C_F`
such that with `δ = 1 ∧ y ∧ (π − y)` and `M = 1 + |x|` the numbers `|log |F'(z)||`, `log⁺ |F(z)|` and
`−log dist(F(z), ∂C)` are at most `K (M + |log δ|)`, and
`|F(z) − F(w)| ≥ e^{−KM} δ(z)^K (1 ∧ |z − w|)`. Text: the three displays after "Write δ(z)" in the
proof of Lemma 6.1, with an unspecified power of `δ` in place of 1, 3, 2. -/
theorem distortion_strip {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F stripArea)
    (hinj : InjOn F stripArea) (hC : F '' stripArea ≠ univ) : ∃ K : ℝ, Distorts F K := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_log_deriv hd hinj
  have hκ1 : Real.log koebeCovConst ≤ 0 :=
    Real.log_nonpos koebeCovConst_pos.le (by norm_num [koebeCovConst])
  have hB0 : 0 ≤ Real.log (‖F (mid 0)‖ + 1) := Real.log_nonneg (by linarith [norm_nonneg (F (mid 0))])
  set K := K₀ + 1 - Real.log koebeCovConst + Real.log (‖F (mid 0)‖ + 1) with hKdef
  have hK' : K₀ + 1 - Real.log koebeCovConst ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hL : ∀ z, 1 ≤ size z + |Real.log (depth z)| := fun z => by
    linarith [one_le_size z, abs_nonneg (Real.log (depth z))]
  -- distance from `F z` to a point outside the image of `B(z, δ(z))`
  have hout : ∀ z ∈ stripArea, ∀ p ∉ F '' ball z (depth z),
      Real.exp (-(K * size z)) * depth z ^ K ≤ ‖F z - p‖ := fun z hz p hp => by
    simpa using le_norm_sub_of_notMem hd hinj hK hK' hz zero_le_one le_rfl
      (p := p) (by simpa using hp)
  have hsub : ∀ z, ball z (depth z) ⊆ stripArea := fun z =>
    ball_subset_strip (depth_le_im z) (depth_le_sub z)
  -- the image is open, so its frontier lies outside
  have hopen : IsOpen (F '' stripArea) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z, hz, rfl⟩
    have hpz : 0 < ‖deriv F z‖ :=
      norm_pos_iff.2 (deriv_ne_zero_of_injOn isOpen_strip hd hinj hz)
    refine ⟨_, (ball_subset_image_koebe (hd.mono (hsub z)) (hinj.mono (hsub z))).trans
      (image_mono (hsub z)), isOpen_ball, mem_ball_self ?_⟩
    have := koebeCovConst_pos
    have := depth_pos hz
    positivity
  have hfr : (frontier (F '' stripArea)).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨_, mem_image_of_mem F (mid_mem 0)⟩, hC⟩
  have hinf : ∀ z ∈ stripArea, Real.exp (-(K * size z)) * depth z ^ K ≤
      infDist (F z) (frontier (F '' stripArea)) := fun z hz => by
    rw [le_infDist hfr]
    intro p hp
    rw [dist_eq_norm]
    refine hout z hz p fun h => ?_
    rw [hopen.frontier_eq] at hp
    exact hp.2 (image_mono (hsub z) h)
  have hpos : ∀ z ∈ stripArea, 0 < Real.exp (-(K * size z)) * depth z ^ K := fun z hz =>
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (depth_pos hz) _)
  refine ⟨K, hK1, fun z hz => deriv_ne_zero_of_injOn isOpen_strip hd hinj hz, fun z hz => ?_,
    fun z hz => ?_, fun z hz => (hpos z hz).trans_le (hinf z hz), fun z hz => ?_,
    fun z hz w hw => ?_, fun z hz p hp => hout z hz p fun h => hp (image_mono (hsub z) h)⟩
  · exact (hK z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hL z)))
  · have h1 := norm_le_of_log_deriv hd hinj hK₀ hK hz
    have hLz := hL z
    set L := size z + |Real.log (depth z)|
    have h2 : 1 ≤ Real.exp ((K₀ + 1) * L) := Real.one_le_exp (by positivity)
    have h3 : max 1 ‖F z‖ ≤ (‖F (mid 0)‖ + 1) * Real.exp ((K₀ + 1) * L) :=
      max_le (by nlinarith [norm_nonneg (F (mid 0))]) (by nlinarith [norm_nonneg (F (mid 0))])
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h4
    rw [Real.posLog_eq_log_max_one (norm_nonneg _)]
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_left hLz hB0
    have h6 := mul_nonneg (neg_nonneg.2 hκ1) (zero_le_one.trans hLz)
    rw [hKdef]
    nlinarith
  · have h := Real.log_le_log (hpos z hz) (hinf z hz)
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (depth_pos hz) _).ne',
      Real.log_exp, Real.log_rpow (depth_pos hz)] at h
    rw [abs_of_nonpos (Real.log_nonpos (depth_pos hz).le (depth_le_one z))]
    linarith
  · refine le_norm_sub_of_notMem hd hinj hK hK' hz (by positivity) (min_le_left _ _) ?_
    rintro ⟨u, hu, huw⟩
    have huS : u ∈ stripArea := hsub z (ball_subset_ball
      (mul_le_of_le_one_right (depth_pos hz).le (min_le_left _ _)) hu)
    rw [hinj huS hw huw, mem_ball, dist_comm, dist_eq_norm] at hu
    have h1 : depth z * min 1 ‖z - w‖ ≤ ‖z - w‖ :=
      (mul_le_of_le_one_left (by positivity) (depth_le_one z)).trans (min_le_right _ _)
    linarith

end MoT.S06O1
