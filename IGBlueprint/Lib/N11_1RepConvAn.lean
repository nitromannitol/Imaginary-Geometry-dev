import Mathlib

/-! # Node 11.1, `Conv`: holomorphic functions whose imaginary parts converge pointwise

A family of holomorphic functions on a connected open set with bounded imaginary parts, which converge pointwise,
converges locally uniformly as soon as it converges at one point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_1Rep

/-- The derivative at the centre of a circle, from the imaginary part. -/
def dIm (r : ℝ) (h : ℂ → ℝ) (z : ℂ) : ℂ :=
  (Real.pi * r : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (h (circleMap z r θ) : ℂ) * (Complex.I * Complex.exp (-(θ * Complex.I)))

theorem deriv_eq_dIm {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ} {r : ℝ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hr : 0 < r) (hz : closedBall z r ⊆ U) : deriv f z = dIm r (fun w => (f w).im) z := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hpc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hcm : ∀ θ : ℝ, circleMap z r θ ∈ U := fun θ => hz (sphere_subset_closedBall (circleMap_mem_sphere z hr.le θ))
  have hfc : Continuous fun θ : ℝ => f (circleMap z r θ) :=
    hf.continuousOn.comp_continuous (continuous_circleMap z r) hcm
  set A := ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-(θ * Complex.I)) * f (circleMap z r θ) with hA
  have h1 : deriv f z = (2 * Real.pi * r : ℂ)⁻¹ * A := by
    rw [← Complex.cderiv_eq_deriv hU hf hr hz, Complex.cderiv, circleIntegral]
    rw [smul_eq_mul, hA, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, circleMap, zero_add, add_sub_cancel_left, smul_eq_mul]
    rw [Complex.exp_neg]
    have he := Complex.exp_ne_zero (θ * Complex.I)
    have hI := Complex.I_ne_zero
    field_simp
  have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (θ * Complex.I) * f (circleMap z r θ) = 0 := by
    have h3 : ∮ w in C(z, r), f w = 0 :=
      (hf.mono hz).diffContOnCl_ball (subset_refl _) |>.circleIntegral_eq_zero hr.le
    rw [circleIntegral] at h3
    have h4 : (r * Complex.I : ℂ) * ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (θ * Complex.I) * f (circleMap z r θ) = 0 := by
      rw [← intervalIntegral.integral_const_mul, ← h3]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, circleMap, zero_add, smul_eq_mul]
      ring
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hrc Complex.I_ne_zero)
  have h5 : ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (-(θ * Complex.I)) * conj (f (circleMap z r θ)) = 0 := by
    have h6 := congrArg conj h2
    rw [map_zero] at h6
    rw [← h6, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, mul_neg]
  have h7 : A = 2 * ∫ θ in (0 : ℝ)..2 * Real.pi, ((f (circleMap z r θ)).im : ℂ) * (Complex.I * Complex.exp (-(θ * Complex.I))) := by
    rw [← sub_zero A, ← h5, hA, ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
    · refine intervalIntegral.integral_congr fun θ _ => ?_
      show _ * f _ - _ * conj (f _) = _
      rw [← mul_sub, Complex.sub_conj]
      push_cast
      ring
    · exact ((by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I))).mul hfc).intervalIntegrable _ _
    · exact ((by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I))).mul
        (Complex.continuous_conj.comp hfc)).intervalIntegrable _ _
  rw [h1, h7, dIm, ← mul_assoc]
  congr 1
  field_simp

theorem norm_dIm_le {h : ℂ → ℝ} {M r : ℝ} {z : ℂ} (hr : 0 < r) (hM : ∀ w ∈ sphere z r, |h w| ≤ M) :
    ‖dIm r h z‖ ≤ 2 * M / r := by
  have h1 : ‖∫ θ in (0 : ℝ)..2 * Real.pi, (h (circleMap z r θ) : ℂ) * (Complex.I * Complex.exp (-(θ * Complex.I)))‖ ≤
      M * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    have h2 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, Complex.norm_I, h2, Complex.norm_real, mul_one, mul_one]
    exact hM _ (circleMap_mem_sphere z hr.le θ)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
  rw [dIm, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ (by have := Real.pi_pos; positivity)]
  refine h1.trans (le_of_eq ?_)
  field_simp

variable {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated] {L : ι → ℂ → ℂ} {O : Set ℂ} {M : ℝ}

/-- The hypotheses on the family. -/
structure ImFam (F : Filter ι) (L : ι → ℂ → ℂ) (O : Set ℂ) (M : ℝ) : Prop where
  op : IsOpen O
  diff : ∀ᶠ s in F, DifferentiableOn ℂ (L s) O
  bd : ∀ᶠ s in F, ∀ z ∈ O, |(L s z).im| ≤ M
  im : ∀ z ∈ O, ∃ φ : ℝ, Tendsto (fun s => (L s z).im) F (𝓝 φ)

omit [F.IsCountablyGenerated] in
theorem ImFam.deriv_le (h : ImFam F L O M) {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : closedBall z (2 * r) ⊆ O) :
    ∀ᶠ s in F, ∀ w ∈ closedBall z r, DifferentiableAt ℂ (L s) w ∧ ‖deriv (L s) w‖ ≤ 2 * M / r := by
  filter_upwards [h.diff, h.bd] with s h1 h2 w hw
  have h3 : closedBall w r ⊆ O := (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hw])).trans hz
  refine ⟨h1.differentiableAt (h.op.mem_nhds (h3 (mem_closedBall_self hr.le))), ?_⟩
  rw [deriv_eq_dIm h.op h1 hr h3]
  exact norm_dIm_le hr fun y hy => h2 y (h3 (sphere_subset_closedBall hy))

theorem ImFam.deriv_lim (h : ImFam F L O M) {z : ℂ} (hz : z ∈ O) :
    ∃ d : ℂ, Tendsto (fun s => deriv (L s) z) F (𝓝 d) := by
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1 (h.op.mem_nhds hz)
  choose! φ hφ using h.im
  refine ⟨dIm r φ z, ?_⟩
  have hs : ∀ θ : ℝ, circleMap z r θ ∈ O := fun θ => hrO (sphere_subset_closedBall (circleMap_mem_sphere z hr.le θ))
  have h1 : Tendsto (fun s => dIm r (fun w => (L s w).im) z) F (𝓝 (dIm r φ z)) := by
    refine Tendsto.const_mul _ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [h.diff] with s h2
      have h3 : Continuous fun θ : ℝ => ((L s (circleMap z r θ)).im : ℂ) :=
        Complex.continuous_ofReal.comp (Complex.continuous_im.comp
          (h2.continuousOn.comp_continuous (continuous_circleMap z r) hs))
      exact (h3.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [h.bd] with s h2
      refine Eventually.of_forall fun θ _ => ?_
      have h4 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, Complex.norm_I, h4, Complex.norm_real, mul_one, mul_one]
      exact h2 _ (hs θ)
    · refine Eventually.of_forall fun θ _ => ?_
      exact ((Complex.continuous_ofReal.tendsto _).comp (hφ _ (hs θ))).mul_const _
  refine h1.congr' ?_
  filter_upwards [h.diff] with s h2 using (deriv_eq_dIm h.op h2 hr hrO).symm

/-- Convergence at the centre of a ball gives convergence in a smaller ball. -/
theorem ImFam.ball_lim (h : ImFam F L O M) {z w : ℂ} {r : ℝ} (hr : 0 < r) (hz : closedBall z (2 * r) ⊆ O)
    (hw : w ∈ closedBall z r) {a : ℂ} (ha : Tendsto (fun s => L s z) F (𝓝 a)) :
    ∃ b : ℂ, Tendsto (fun s => L s w) F (𝓝 b) := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t * (w - z) ∈ closedBall z r := fun t ht => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have := mem_closedBall.1 hw
    rw [dist_eq_norm] at this
    nlinarith [ht.2, norm_nonneg (w - z), ht.1]
  have hsO : ∀ t ∈ Icc (0 : ℝ) 1, z + t * (w - z) ∈ O := fun t ht =>
    hz (closedBall_subset_closedBall (by linarith) (hseg t ht))
  choose! d hd using fun y (hy : y ∈ O) => h.deriv_lim hy
  have h1 : Tendsto (fun s => ∫ t in (0 : ℝ)..1, deriv (L s) (z + t * (w - z)) * (w - z)) F
      (𝓝 (∫ t in (0 : ℝ)..1, d (z + t * (w - z)) * (w - z))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M / r * ‖w - z‖) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [h.diff] with s h2
      have h3 : ContinuousOn (fun t : ℝ => deriv (L s) (z + t * (w - z)) * (w - z)) (Icc 0 1) :=
        ((h2.deriv h.op).continuousOn.comp (by fun_prop) hsO).mul continuousOn_const
      rw [uIoc_of_le zero_le_one]
      exact (h3.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [h.deriv_le hr hz] with s h2
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h2 _ (hseg t (Ioc_subset_Icc_self ht))).2 (norm_nonneg _)
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact (hd _ (hsO t (Ioc_subset_Icc_self ht))).mul_const _
  refine ⟨_, (ha.add h1).congr' ?_⟩
  filter_upwards [h.diff] with s h2
  have h3 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => L s (z + t * (w - z))) (deriv (L s) (z + t * (w - z)) * (w - z)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h4 := (h2.differentiableAt (h.op.mem_nhds (hsO t ht))).hasDerivAt
    have h5 : HasDerivAt (fun t : ℝ => z + t * (w - z)) (w - z) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - z)).const_add z
    exact h4.comp_of_eq t h5 rfl
  have h6 : ContinuousOn (fun t : ℝ => deriv (L s) (z + t * (w - z)) * (w - z)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((h2.deriv h.op).continuousOn.comp (by fun_prop) hsO).mul continuousOn_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 h6.intervalIntegrable]
  simp

/-- **Locally uniform convergence.** -/
theorem ImFam.lim (h : ImFam F L O M) [F.NeBot] (hO : IsPreconnected O) {z₀ : ℂ} (hz₀ : z₀ ∈ O) {a : ℂ}
    (ha : Tendsto (fun s => L s z₀) F (𝓝 a)) : ∃ Λ : ℂ → ℂ, TendstoLocallyUniformlyOn L Λ F O := by
  set A : Set ℂ := {z | z ∈ O ∧ ∃ b : ℂ, Tendsto (fun s => L s z) F (𝓝 b)} with hA
  have hball : ∀ z ∈ O, ∃ r > 0, closedBall z (2 * r) ⊆ O := fun z hz => by
    obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 (h.op.mem_nhds hz)
    exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ _ (two_ne_zero)]⟩
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, b, hb⟩
    obtain ⟨r, hr, h1⟩ := hball z hz
    filter_upwards [closedBall_mem_nhds z hr] with w hw
    exact ⟨h1 (closedBall_subset_closedBall (by linarith) hw), h.ball_lim hr h1 hw hb⟩
  have hsub : O ⊆ A := by
    refine hO.subset_of_closure_inter_subset hAo ⟨z₀, hz₀, hz₀, a, ha⟩ ?_
    rintro z ⟨hzc, hz⟩
    obtain ⟨r, hr, h1⟩ := hball z hz
    obtain ⟨y, ⟨-, b, hb⟩, hy⟩ := mem_closure_iff.1 hzc (r / 2) (half_pos hr)
    refine ⟨hz, h.ball_lim (half_pos hr) ((closedBall_subset_closedBall' ?_).trans h1) (mem_closedBall.2 hy.le) hb⟩
    rw [dist_comm]
    linarith
  choose! Λ hΛ using fun z (hz : z ∈ O) => (hsub hz).2
  refine ⟨Λ, Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε z hz => ?_⟩
  obtain ⟨r, hr, h1⟩ := hball z hz
  set C := |2 * M / r| + 1 with hC
  have hC0 : 0 < C := by positivity
  set ρ := min r (ε / (4 * C)) with hρ
  have hρ0 : 0 < ρ := lt_min hr (by positivity)
  have hsm : C * ρ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le).trans (le_of_eq ?_)
    field_simp
  have hlip : ∀ᶠ s in F, ∀ w ∈ closedBall z ρ, ‖L s w - L s z‖ ≤ ε / 4 := by
    filter_upwards [h.deriv_le hr h1] with s h2 w hw
    have h3 := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le (f := L s) (C := C) (fun x hx => (h2 x hx).1)
      (fun x hx => (h2 x hx).2.trans ((le_abs_self _).trans (by linarith))) (mem_closedBall_self hr.le)
      (closedBall_subset_closedBall (min_le_left _ _) hw)
    refine h3.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hC0.le) hsm)
    rw [← dist_eq_norm]; exact mem_closedBall.1 hw
  refine ⟨closedBall z ρ, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hρ0), ?_⟩
  have hΛl : ∀ w ∈ closedBall z ρ, ‖Λ w - Λ z‖ ≤ ε / 4 := fun w hw =>
    le_of_tendsto ((hΛ w (h1 (closedBall_subset_closedBall ((min_le_left _ _).trans (by linarith)) hw))).sub (hΛ z hz)).norm
      (hlip.mono fun s hs => hs w hw)
  filter_upwards [hlip, Metric.tendsto_nhds.1 (hΛ z hz) (ε / 4) (by positivity)] with s h2 h3 w hw
  have h4 := h2 w hw
  have h5 := hΛl w hw
  rw [dist_eq_norm] at h3 ⊢
  have h6 : Λ w - L s w = (Λ w - Λ z) - (L s w - L s z) - (L s z - Λ z) := by ring
  rw [h6]
  have h7 := norm_sub_le (Λ w - Λ z - (L s w - L s z)) (L s z - Λ z)
  have h8 := norm_sub_le (Λ w - Λ z) (L s w - L s z)
  linarith

end IGBlueprint.Lib.N11_1Rep
