import IGBlueprint.Lib.N74_1Sph
import IGBlueprint.Lib.N27_1FinIdxB

/-!
# Node 27.6: injective analytic maps do not vanish at the boundary

`liminf_ae`: a bounded analytic function on the disc without zeros has no radial limit `0`, for almost every angle.
`tail_ae`, `radial_of_seq`: for an injective one the radial limits exist. `semicircle`: near a real point where an injective
analytic function on the half-plane has small values there are semicircles on which it is small.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N74_1Area IGBlueprint.Lib.N74_1Sph

/-- The point of the disc. -/
def cir (r θ : ℝ) : ℂ := pz 0 r θ

theorem cir_eq (r θ : ℝ) : cir r θ = circleMap 0 r θ := by
  unfold cir pz circleMap
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem norm_cir {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖cir r θ‖ = r := by
  rw [cir_eq]; simp [circleMap, abs_of_nonneg hr]

/-- **The mean value**: for almost every angle the logarithm does not tend to infinity. -/
theorem liminf_ae {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, b z ≠ 0) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ C) :
    ∀ᵐ θ ∂volume.restrict (Ioc (-π) π), ¬ Tendsto (fun r => b (cir r θ)) (𝓝[<] 1) (𝓝 0) := by
  have hC0 : 0 < C := (norm_pos_iff.2 (h0 0 (mem_ball_self one_pos))).trans_le (hC 0 (mem_ball_self one_pos))
  let g : ℂ → ℝ := fun z => Real.log C - Real.log ‖b z‖
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ g z := fun z hz =>
    sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 (h0 z hz)) (hC z hz))
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < r n ∧ r n < 1 := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h1]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by show 0 < 1 - _; linarith, by show 1 - _ < 1; linarith⟩
  have hrt : Tendsto r atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => (hr0 n).2⟩
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (h1.inv_tendsto_atTop).const_sub 1
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    show 1 - ((n : ℝ) + 2)⁻¹ = 1 - 1 / ((n : ℝ) + 2)
    rw [one_div]
  have hin : ∀ n θ, cir (r n) θ ∈ ball (0 : ℂ) 1 := fun n θ => by
    rw [mem_ball_zero_iff, norm_cir (hr0 n).1.le]; exact (hr0 n).2
  have hcc : ∀ n, Continuous fun θ => cir (r n) θ := fun n => continuous_pz' 0 (r n)
  have hgc : ∀ n, Continuous fun θ => g (cir (r n) θ) := fun n => by
    refine continuous_const.sub (Continuous.log ?_ fun θ => norm_ne_zero_iff.2 (h0 _ (hin n θ)))
    exact (hb.continuousOn.comp_continuous (hcc n) (hin n)).norm
  -- the mean
  have hmean : ∀ n, ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal (g (cir (r n) θ)) = ENNReal.ofReal (2 * π * g 0) := fun n => by
    have h1 : Real.circleAverage (fun z => Real.log ‖b z‖) 0 (r n) = Real.log ‖b 0‖ := by
      have h3 : closedBall (0 : ℂ) |r n| ⊆ ball 0 1 := closedBall_subset_ball (by rw [abs_of_pos (hr0 n).1]; exact (hr0 n).2)
      exact AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
        (fun z hz => hb.analyticAt (isOpen_ball.mem_nhds (h3 hz))) fun z hz => h0 z (h3 hz)
    have hlc : Continuous fun θ => Real.log ‖b (cir (r n) θ)‖ :=
      Continuous.log ((hb.continuousOn.comp_continuous (hcc n) (hin n)).norm) fun θ => norm_ne_zero_iff.2 (h0 _ (hin n θ))
    have h2 : ∫ θ in Ioc (-π) π, g (cir (r n) θ) = 2 * π * g 0 := by
      have hπ : (-π) ≤ π := by linarith [Real.pi_pos]
      rw [← intervalIntegral.integral_of_le hπ]
      rw [Real.circleAverage_def, smul_eq_mul] at h1
      have hper : Function.Periodic (fun θ => Real.log ‖b (circleMap 0 (r n) θ)‖) (2 * π) := fun θ => by
        show Real.log ‖b (circleMap 0 (r n) (θ + 2 * π))‖ = _
        rw [periodic_circleMap]
      have h3 := hper.intervalIntegral_add_eq (-π) 0
      rw [zero_add, show -π + 2 * π = π by ring] at h3
      rw [← h3] at h1
      have h4 : ∫ θ in (-π)..π, Real.log ‖b (cir (r n) θ)‖ = 2 * π * Real.log ‖b 0‖ := by
        rw [← h1]
        simp only [cir_eq]
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      show ∫ θ in (-π)..π, (Real.log C - Real.log ‖b (cir (r n) θ)‖) = 2 * π * (Real.log C - Real.log ‖b 0‖)
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hlc.intervalIntegrable _ _), h4,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← h2, ofReal_integral_eq_lintegral_ofReal]
    · exact ((hgc n).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact .of_forall fun θ => hg0 _ (hin n θ)
  have hfat : ∫⁻ θ in Ioc (-π) π, liminf (fun n => ENNReal.ofReal (g (cir (r n) θ))) atTop ≤ ENNReal.ofReal (2 * π * g 0) := by
    refine (lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp (hgc n).measurable).trans ?_
    simp only [Function.comp, hmean, liminf_const, le_refl]
  have hae := ae_lt_top (Measurable.liminf fun n => ENNReal.measurable_ofReal.comp (hgc n).measurable)
    (hfat.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hae] with θ hθ hlim
  have h1 : Tendsto (fun n => ‖b (cir (r n) θ)‖) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hlim.comp hrt).norm, .of_forall fun n => ?_⟩
    exact norm_ne_zero_iff.2 (h0 _ (hin n θ))
  have h2 : Tendsto (fun n => ENNReal.ofReal (g (cir (r n) θ))) atTop (𝓝 ⊤) := by
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    exact tendsto_atTop_add_const_left _ (Real.log C) (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp h1))
  have hθ : liminf (fun n => ENNReal.ofReal (g (cir (r n) θ))) atTop < ⊤ := hθ
  rw [h2.liminf_eq] at hθ
  exact lt_irrefl _ hθ

/-- **The radial lengths are finite** for almost every angle. -/
theorem tail_ae {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b (ball 0 1)) (hi : InjOn b (ball 0 1)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ C) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖deriv b (cir r θ)‖ₑ ≠ ⊤ := by
  let G : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator fun z => ENNReal.ofReal (‖deriv b z‖ ^ 2)
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp ((measurable_deriv b).norm.pow_const 2)).indicator
    isOpen_ball.measurableSet
  have h1 : ∫⁻ z, G z < ⊤ := by
    rw [lintegral_indicator isOpen_ball.measurableSet, ← volume_image isOpen_ball hb hi]
    refine (measure_mono (t := closedBall 0 C) ?_).trans_lt measure_closedBall_lt_top
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hC z hz)
  have h2 := (polar_le G hGm 0 (a := 1 / 2) (b := 1) (by norm_num)).trans_lt h1
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * G (cir q.1 q.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hGm.comp (continuous_pz 0).measurable)
  have h3 : ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal r * G (cir r θ) < ⊤ := by
    refine lt_of_eq_of_lt ?_ h2
    rw [lintegral_lintegral_swap (f := fun θ r => ENNReal.ofReal r * G (cir r θ)) (hm.comp measurable_swap).aemeasurable]
    refine lintegral_congr fun r => ?_
    exact lintegral_const_mul _ (hGm.comp (continuous_pz' 0 r).measurable)
  have h4 := ae_lt_top' (hm.comp measurable_swap).lintegral_prod_right'.aemeasurable h3.ne
  filter_upwards [h4] with θ hθ
  have h5 : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ‖deriv b (cir r θ)‖ₑ ≤ 1 + 2 * (ENNReal.ofReal r * G (cir r θ)) := fun r hr => by
    have h6 : cir r θ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_cir (by linarith [hr.1])]; exact hr.2
    have h7 : G (cir r θ) = ENNReal.ofReal (‖deriv b (cir r θ)‖ ^ 2) := indicator_of_mem h6 _
    rw [h7, ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith [hr.1]), ← ENNReal.ofReal_one,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by have := hr.1; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 := sq_nonneg (‖deriv b (cir r θ)‖ - 1)
    have h9 : ‖deriv b (cir r θ)‖ ^ 2 ≤ 2 * (r * ‖deriv b (cir r θ)‖ ^ 2) := by
      nlinarith [sq_nonneg ‖deriv b (cir r θ)‖, hr.1]
    nlinarith
  refine ((setLIntegral_mono' measurableSet_Ioo h5).trans_lt ?_).ne
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ (by simp)]
  refine ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp) hθ⟩

/-- Small values at radii near one give the radial limit zero. -/
theorem radial_of_seq {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b (ball 0 1)) {θ : ℝ}
    (hf : ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖deriv b (cir r θ)‖ₑ ≠ ⊤)
    (hs : ∀ ε > 0, ∀ r₀ < (1 : ℝ), ∃ r ∈ Ioo r₀ 1, ‖b (cir r θ)‖ < ε) :
    Tendsto (fun r => b (cir r θ)) (𝓝[<] 1) (𝓝 0) := by
  have h1 : Tendsto (fun r₀ : ℝ => ∫⁻ r in Ioo r₀ 1, ‖deriv b (cir r θ)‖ₑ ∂volume.restrict (Ioo (1 / 2 : ℝ) 1)) (𝓝[<] 1)
      (𝓝 0) := by
    refine tendsto_setLIntegral_zero hf ?_
    have h2 : Tendsto (fun r₀ : ℝ => ENNReal.ofReal (1 - r₀)) (𝓝[<] 1) (𝓝 0) := by
      have h3 : Tendsto (fun r₀ : ℝ => 1 - r₀) (𝓝[<] 1) (𝓝 (1 - 1)) := (tendsto_id.const_sub 1).mono_left nhdsWithin_le_nhds
      rw [sub_self] at h3
      simpa using ENNReal.tendsto_ofReal h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun r₀ => ?_
    refine (Measure.restrict_apply_le _ _).trans ?_
    rw [Real.volume_Ioo]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h2 : ∀ᶠ r₀ : ℝ in 𝓝[<] 1, (1 / 2 : ℝ) < r₀ := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  filter_upwards [h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε))), h2, self_mem_nhdsWithin] with r₀ h3 h4 h5
  obtain ⟨r, hr, h6⟩ := hs (ε / 2) (half_pos hε) r₀ h5
  have hin : ∀ t ∈ Icc r₀ r, cir t θ ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_cir (by linarith [ht.1])]; exact ht.2.trans_lt hr.2
  have hcd : ContDiff ℝ 1 fun t : ℝ => cir t θ := by
    unfold cir pz
    exact contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
  have h7 := enorm_sub_le_of_hasDerivAt (f := fun t => b (cir t θ))
    (f' := fun t => deriv b (cir t θ) * (Real.cos θ + Real.sin θ * Complex.I)) hr.1.le
    (((hb.contDiffOn isOpen_ball).restrict_scalars ℝ).comp hcd.contDiffOn hin) fun t ht => by
      have h8 : HasDerivAt (fun t : ℝ => cir t θ) ((Real.cos θ + Real.sin θ * Complex.I : ℂ)) t := by
        unfold cir pz
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (Real.cos θ + Real.sin θ * Complex.I : ℂ)).const_add 0
      exact (hb.differentiableAt (isOpen_ball.mem_nhds (hin t ht))).hasDerivAt.comp_of_eq t h8 rfl
  have h9 : ‖b (cir r θ) - b (cir r₀ θ)‖ₑ < ENNReal.ofReal (ε / 2) := by
    refine (h7.trans ?_).trans_lt h3
    rw [Measure.restrict_restrict measurableSet_Ioo]
    rw [setLIntegral_congr (Ioo_ae_eq_Icc (a := r₀) (b := r)).symm]
    refine (lintegral_mono fun t => ?_).trans (lintegral_mono_set fun t ht => ⟨⟨ht.1, ht.2.trans hr.2⟩, h4.trans ht.1, ht.2.trans hr.2⟩)
    rw [enorm_mul]
    refine (mul_le_of_le_one_right zero_le ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Complex.norm_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (half_pos hε)] at h9
  rw [dist_zero_right]
  calc ‖b (cir r₀ θ)‖ = ‖b (cir r θ) - (b (cir r θ) - b (cir r₀ θ))‖ := by congr 1; ring
    _ ≤ ‖b (cir r θ)‖ + ‖b (cir r θ) - b (cir r₀ θ)‖ := norm_sub_le _ _
    _ < ε := by linarith

/-- **Semicircles with small values.** -/
theorem semicircle {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b H) (hi : InjOn b H) {C : ℝ} (hC : ∀ z ∈ H, ‖b z‖ ≤ C) {x : ℝ}
    (hx : ∀ ε > 0, ∃ r > 0, ∀ ρ ∈ Ioo 0 r, ∃ z ∈ H, ‖z - x‖ = ρ ∧ ‖b z‖ < ε) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ ρ ∈ Ioo 0 R, ∀ z ∈ H, ‖z - x‖ = ρ → ‖b z‖ < ε := by
  obtain ⟨r, hr, h1⟩ := hx (ε / 2) (half_pos hε)
  let g : ℂ → ℝ≥0∞ := H.indicator fun z => ‖deriv b z‖ₑ
  have hHo : IsOpen H := N27_1Fin.isOpen_H
  have hgm : Measurable g := (measurable_deriv b).enorm.indicator hHo.measurableSet
  have h2 : ∫⁻ z, g z ^ 2 < ⊤ := by
    have h3 : (fun z => g z ^ 2) = H.indicator fun z => ENNReal.ofReal (‖deriv b z‖ ^ 2) := by
      funext z
      by_cases hz : z ∈ H
      · simp only [g, indicator_of_mem hz]
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      · simp only [g, indicator_of_notMem hz]; simp
    rw [h3, lintegral_indicator hHo.measurableSet, ← volume_image hHo hb hi]
    refine (measure_mono (t := closedBall 0 C) ?_).trans_lt measure_closedBall_lt_top
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hC z hz)
  set I := (∫⁻ z, g z ^ 2).toReal with hI
  have hI' : ∫⁻ z, g z ^ 2 = ENNReal.ofReal I := (ENNReal.ofReal_toReal h2.ne).symm
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set B := min r R with hB
  have hB0 : 0 < B := lt_min hr hR
  set T := (2 * π * I + 1) / (ε / 2) ^ 2 with hT
  have hT0 : 0 < T := by have := Real.pi_pos; positivity
  obtain ⟨ρ, hρ, h3⟩ := exists_good_radius hgm (x : ℂ) (a := B * Real.exp (-T)) (b := B) (by positivity)
    (mul_lt_of_lt_one_right hB0 (Real.exp_lt_one_iff.2 (by linarith)))
  have h4 : B / (B * Real.exp (-T)) = Real.exp T := by
    rw [Real.exp_neg]; field_simp
  rw [h4, Real.log_exp, hI', ← ENNReal.ofReal_mul (by positivity)] at h3
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ.1
  have h5 : ell g x ρ < ENNReal.ofReal (ε / 2) := by
    by_contra h6
    have h6 := not_lt.1 h6
    have h7 : ENNReal.ofReal ((ε / 2) ^ 2 * T) ≤ ENNReal.ofReal (2 * π * I) := by
      refine le_trans ?_ h3
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      gcongr
    rw [ENNReal.ofReal_le_ofReal_iff (by have := Real.pi_pos; positivity)] at h7
    have h8 : (ε / 2) ^ 2 * T = 2 * π * I + 1 := by rw [hT]; field_simp
    linarith
  refine ⟨ρ, ⟨hρ0, hρ.2.trans_le (min_le_right _ _)⟩, fun z hz hzρ => ?_⟩
  obtain ⟨w, hw, hwρ, hwb⟩ := h1 ρ ⟨hρ0, hρ.2.trans_le (min_le_left _ _)⟩
  have hpar : ∀ z ∈ H, ‖z - x‖ = ρ → ∃ θ ∈ Ioo 0 π, z = pz x ρ θ := fun z hz h => by
    have h7 : 0 < (z - x).im := by simpa using (show 0 < z.im from hz)
    refine ⟨(z - x).arg, ⟨?_, ?_⟩, ?_⟩
    · exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h7.le) fun h8 => by
        have := (Complex.arg_eq_zero_iff.1 h8.symm).2; linarith
    · exact Complex.arg_lt_pi_iff.2 (Or.inr h7.ne')
    · have h9 := Complex.norm_mul_cos_add_sin_mul_I (z - x)
      unfold pz
      rw [← h]; push_cast
      rw [h9]; ring
  have hall : ∀ θ ∈ Ioo 0 π, pz x ρ θ ∈ H := fun θ hθ => by
    show 0 < (pz x ρ θ).im
    have := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have e : (pz x ρ θ).im = ρ * Real.sin θ := by
      unfold pz
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.add_re]
      ring
    rw [e]; positivity
  have hdist : ∀ θ₁ ∈ Ioo 0 π, ∀ θ₂ ∈ Ioo 0 π, θ₁ ≤ θ₂ → ‖b (pz x ρ θ₂) - b (pz x ρ θ₁)‖ < ε / 2 := fun θ₁ h1 θ₂ h2 h12 => by
    have h7 := (enorm_sub_le_ell hHo hb x hρ0.le h12 (fun t ht => ⟨by linarith [ht.1, h1.1, Real.pi_pos], ht.2.trans h2.2.le⟩)
      fun t ht => hall t ⟨h1.1.trans_le ht.1, ht.2.trans_lt h2.2⟩).trans_lt h5
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (half_pos hε)] at h7
  obtain ⟨θ₁, ht1, rfl⟩ := hpar z hz hzρ
  obtain ⟨θ₂, ht2, rfl⟩ := hpar w hw hwρ
  have h8 : ‖b (pz x ρ θ₁) - b (pz x ρ θ₂)‖ < ε / 2 := by
    rcases le_total θ₁ θ₂ with h | h
    · rw [norm_sub_rev]; exact hdist _ ht1 _ ht2 h
    · exact hdist _ ht2 _ ht1 h
  calc ‖b (pz x ρ θ₁)‖ = ‖b (pz x ρ θ₂) + (b (pz x ρ θ₁) - b (pz x ρ θ₂))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

end IGBlueprint.Lib.N27_6Fin
