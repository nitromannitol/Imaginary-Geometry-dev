import IGBlueprint.Lib.MathlibAll
import LQGMetric.Papers.MQ.HarmGrad

/-! # Removable isolated singularities of bounded harmonic functions

`exists_tendsto_of_bounded`: a real harmonic function on a punctured disk that is bounded there
has a limit at the center. Proof: its complex partial `g = ∂ₓE − i∂ᵧE` is holomorphic with
`‖(z − c) g z‖` bounded (gradient estimate `LQGMetric.MQ.norm_fderiv_le_of_harmonic`), so
`(z − c) g` extends holomorphically and `g = a/(z − c) + h` with `h` holomorphic. With a primitive
`H` of `h`, `Φ = E − Re H − (Re a) log‖z − c‖` has derivative `v ↦ Re (v · i (Im a)/(z − c))`.
Along a circle this forces `Im a = 0` (periodicity); then `Φ` is constant on the connected punctured
disk, boundedness of `E` forces `Re a = 0`, and `E = const + Re H` near the center. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex InnerProductSpace Real

namespace IGBlueprint.Lib.HarmRemovable

/-- The real-linear form `v ↦ Re (v * w)`. -/
def ell (w : ℂ) : ℂ →L[ℝ] ℝ :=
  reCLM.comp (((1 : ℂ →L[ℂ] ℂ).smulRight w).restrictScalars ℝ)

theorem ell_apply (w v : ℂ) : ell w v = (v * w).re := by
  simp [ell]

theorem ell_sub (w₁ w₂ : ℂ) : ell (w₁ - w₂) = ell w₁ - ell w₂ :=
  ContinuousLinearMap.ext fun v => by simp [ell_apply, mul_sub]

theorem ell_ofReal_mul (α : ℝ) (w : ℂ) : ell ((α : ℂ) * w) = α • ell w :=
  ContinuousLinearMap.ext fun v => by
    simp only [ell_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [show v * ((α : ℂ) * w) = (α : ℂ) * (v * w) by ring, Complex.re_ofReal_mul]

/-- The complex partial `∂ₓE − i ∂ᵧE`. -/
def cp (E : ℂ → ℝ) (z : ℂ) : ℂ := fderiv ℝ E z 1 - I * fderiv ℝ E z I

theorem fderiv_eq_ell (E : ℂ → ℝ) (z : ℂ) : fderiv ℝ E z = ell (cp E z) :=
  ContinuousLinearMap.ext fun v => by
    have hv : v = v.re • (1 : ℂ) + v.im • I := by
      apply Complex.ext <;> simp
    rw [ell_apply]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    simp only [cp, smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

theorem norm_cp_le (E : ℂ → ℝ) (z : ℂ) : ‖cp E z‖ ≤ 2 * ‖fderiv ℝ E z‖ := by
  have h1 : ‖fderiv ℝ E z 1‖ ≤ ‖fderiv ℝ E z‖ := by
    simpa using (fderiv ℝ E z).le_opNorm (1 : ℂ)
  have h2 : ‖fderiv ℝ E z I‖ ≤ ‖fderiv ℝ E z‖ := by
    simpa using (fderiv ℝ E z).le_opNorm I
  calc ‖cp E z‖ ≤ ‖((fderiv ℝ E z 1 : ℝ) : ℂ)‖ + ‖I * ((fderiv ℝ E z I : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ = ‖fderiv ℝ E z 1‖ + ‖fderiv ℝ E z I‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    _ ≤ 2 * ‖fderiv ℝ E z‖ := by linarith

theorem hasFDerivAt_re {F : ℂ → ℂ} {F' z : ℂ} (h : HasDerivAt F F' z) :
    HasFDerivAt (fun t => (F t).re) (ell F') z :=
  reCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)

theorem hasFDerivAt_log_norm {c z : ℂ} (hz : z ≠ c) :
    HasFDerivAt (fun t => Real.log ‖t - c‖) (ell (z - c)⁻¹) z := by
  have hw : z - c ≠ 0 := sub_ne_zero.2 hz
  by_cases hs : z - c ∈ slitPlane
  · have h := ((hasDerivAt_id' z).sub_const c).clog hs
    have h' : HasDerivAt (fun t => Complex.log (t - c)) ((z - c)⁻¹) z := by
      convert h using 1; rw [one_div]
    have e : (fun t => Real.log ‖t - c‖) = fun t => (Complex.log (t - c)).re := by
      funext t; rw [Complex.log_re]
    rw [e]
    exact hasFDerivAt_re h'
  · have hs' : c - z ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      push_neg at hs
      have hre : (z - c).re ≠ 0 := fun h0 => hw (Complex.ext h0 hs.2)
      left
      rw [show (c - z).re = -(z - c).re by simp]
      have : (z - c).re < 0 := lt_of_le_of_ne hs.1 hre
      linarith
    have h := ((hasDerivAt_id' z).const_sub c).clog hs'
    have h' : HasDerivAt (fun t => Complex.log (c - t)) ((z - c)⁻¹) z := by
      convert h using 1
      rw [show c - z = -(z - c) by ring, div_neg, neg_div, neg_neg, one_div]
    have e : (fun t => Real.log ‖t - c‖) = fun t => (Complex.log (c - t)).re := by
      funext t; rw [Complex.log_re, norm_sub_rev]
    rw [e]
    exact hasFDerivAt_re h'

/-- The punctured ball is preconnected. -/
theorem isPreconnected_ball_diff {c : ℂ} {r : ℝ} : IsPreconnected (ball c r \ {c}) := by
  have e : ball c r \ {c} =
      (fun p : ℝ × ℝ => c + (p.1 : ℂ) * exp (p.2 * I)) '' (Ioo 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      have hw : z - c ≠ 0 := sub_ne_zero.2 hzc
      refine ⟨(‖z - c‖, arg (z - c)), ⟨⟨norm_pos_iff.2 hw, ?_⟩, trivial⟩, ?_⟩
      · rw [← dist_eq_norm]; exact hz
      · simp only
        rw [norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨s, θ⟩, ⟨⟨hs0, hsr⟩, -⟩, rfl⟩
      have hn : ‖(s : ℂ) * exp (θ * I)‖ = s := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hs0.le]
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact hsr
      · have h0 : c + (s : ℂ) * exp (θ * I) = c := h
        have h' : (s : ℂ) * exp (θ * I) = 0 := by
          have := congrArg (fun z => z - c) h0
          simpa using this
        have := congrArg norm h'
        rw [hn, norm_zero] at this
        linarith
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

/-- **A bounded harmonic function on a punctured disk has a limit at the center.** -/
theorem exists_tendsto_of_bounded {E : ℂ → ℝ} {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hE : HarmonicOnNhd E (ball c ρ \ {c})) (hM : ∀ z ∈ ball c ρ \ {c}, |E z| ≤ M) :
    ∃ L, Tendsto E (𝓝[≠] c) (𝓝 L) := by
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by linarith
  set S := ball c r \ {c} with hS
  have hSρ : S ⊆ ball c ρ \ {c} := fun z hz => ⟨ball_subset_ball hrρ.le hz.1, hz.2⟩
  have hSo : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  set g := cp E with hgdef
  have hg : DifferentiableOn ℂ g S := fun z hz =>
    (HarmonicAt.differentiableAt_complex_partial (hE z (hSρ hz))).differentiableWithinAt
  -- the gradient bound
  set M' := |M| + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  have hkb : ∀ z ∈ S, ‖(z - c) * g z‖ ≤ 16 * M' := by
    intro z hz
    have hs : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2)
    have hball : ball z ‖z - c‖ ⊆ ball c ρ \ {c} := by
      intro y hy
      have hy' : dist y z < ‖z - c‖ := hy
      have hzc : dist z c < r := hz.1
      rw [dist_eq_norm] at hzc
      refine ⟨?_, fun hyc => ?_⟩
      · rw [mem_ball]
        calc dist y c ≤ dist y z + dist z c := dist_triangle _ _ _
          _ < ‖z - c‖ + ‖z - c‖ := by rw [dist_eq_norm z c]; linarith
          _ < ρ := by linarith
      · rw [mem_singleton_iff.1 hyc, dist_eq_norm, norm_sub_rev] at hy'
        exact lt_irrefl _ hy'
    have hgrad := LQGMetric.MQ.norm_fderiv_le_of_harmonic (a := 0) hs hM'0
      (fun y hy => hE y (hball hy)) (fun y hy => by
        rw [sub_zero]; exact (hM y (hball hy)).trans (by rw [hM']; linarith [le_abs_self M]))
    calc ‖(z - c) * g z‖ = ‖z - c‖ * ‖g z‖ := norm_mul _ _
      _ ≤ ‖z - c‖ * (2 * (8 * M' / ‖z - c‖)) := by
          gcongr
          exact (norm_cp_le E z).trans (by gcongr)
      _ = 16 * M' := by field_simp; ring
  -- the residue and the holomorphic part
  set k : ℂ → ℂ := fun z => (z - c) * g z with hk
  have hkd : DifferentiableOn ℂ k S :=
    ((differentiableOn_id.sub_const c).mul hg)
  have hbdd : BddAbove (norm ∘ k '' S) :=
    ⟨16 * M', by rintro _ ⟨z, hz, rfl⟩; exact hkb z hz⟩
  set k₁ := Function.update k c (limUnder (𝓝[≠] c) k) with hk₁
  have hk₁d : DifferentiableOn ℂ k₁ (ball c r) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr0) hkd hbdd
  set a := k₁ c with ha
  set h := dslope k₁ c with hh
  have hhd : DifferentiableOn ℂ h (ball c r) :=
    (differentiableOn_dslope (ball_mem_nhds c hr0)).2 hk₁d
  have hgh : ∀ z ∈ S, g z = h z + a * (z - c)⁻¹ := by
    intro z hz
    have hw : z - c ≠ 0 := sub_ne_zero.2 hz.2
    have hk₁z : k₁ z = k z := Function.update_of_ne hz.2 _ _
    rw [hh, dslope_of_ne _ hz.2, slope_def_module, hk₁z, hk, smul_eq_mul]
    field_simp
    ring
  obtain ⟨H, hH⟩ := hhd.isExactOn_ball
  -- the corrected function
  set Φ : ℂ → ℝ := fun z => E z - (H z).re - a.re * Real.log ‖z - c‖ with hΦ
  have hΦd : ∀ z ∈ S, HasFDerivAt Φ (ell ((a.im : ℂ) * I * (z - c)⁻¹)) z := by
    intro z hz
    have hE1 : HasFDerivAt E (ell (g z)) z := by
      have hdiff : DifferentiableAt ℝ E z :=
        (hE z (hSρ hz)).1.differentiableAt two_ne_zero
      rw [← fderiv_eq_ell]; exact hdiff.hasFDerivAt
    have hH1 := hasFDerivAt_re (hH z hz.1)
    have hL := (hasFDerivAt_log_norm hz.2).const_mul a.re
    refine ((hE1.sub hH1).sub hL).congr_fderiv ?_
    rw [hgh z hz, ← ell_ofReal_mul, ← ell_sub, ← ell_sub]
    congr 1
    have ha' : a - (a.re : ℂ) = a.im * I := by apply Complex.ext <;> simp
    linear_combination (z - c)⁻¹ * ha'
  -- `Im a = 0` from a circle
  set R := r / 2 with hR
  have hR0 : 0 < R := by positivity
  have hcS : ∀ θ : ℝ, circleMap c R θ ∈ S := fun θ => by
    refine ⟨?_, fun h0 => ?_⟩
    · rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR0]
      linarith
    · have h1 := congrArg (fun z => ‖z - c‖) (mem_singleton_iff.1 h0)
      simp only [circleMap_sub_center, norm_circleMap_zero, sub_self, norm_zero,
        abs_of_pos hR0] at h1
      linarith
  set ψ : ℝ → ℝ := fun θ => Φ (circleMap c R θ) + a.im * θ with hψ
  have hψd : ∀ θ, HasDerivAt ψ 0 θ := by
    intro θ
    have h1 := (hΦd _ (hcS θ)).comp_hasDerivAt θ (hasDerivAt_circleMap c R θ)
    have h2 := h1.add ((hasDerivAt_id θ).const_mul a.im)
    refine h2.congr_deriv ?_
    have hne : circleMap 0 R θ ≠ 0 := by
      rw [ne_eq, ← norm_eq_zero, norm_circleMap_zero, abs_of_pos hR0]; exact hR0.ne'
    rw [ell_apply, circleMap_sub_center]
    have : circleMap 0 R θ * I * ((a.im : ℂ) * I * (circleMap 0 R θ)⁻¹) = -(a.im : ℂ) := by
      field_simp
      linear_combination (a.im : ℂ) * Complex.I_mul_I
    rw [this]
    simp
  have hψc : ψ (2 * π) = ψ 0 :=
    is_const_of_deriv_eq_zero (fun θ => (hψd θ).differentiableAt) (fun θ => (hψd θ).deriv) _ _
  have him : a.im = 0 := by
    have hper : circleMap c R (2 * π) = circleMap c R 0 := by
      have := periodic_circleMap c R 0
      rwa [zero_add] at this
    simp only [hψ, hper] at hψc
    have : a.im * (2 * π) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd h0 (by positivity)
  -- `Φ` is constant on the punctured disk
  have hΦ0 : ∀ z ∈ S, HasFDerivAt Φ (0 : ℂ →L[ℝ] ℝ) z := by
    intro z hz
    have := hΦd z hz
    rwa [him, Complex.ofReal_zero, zero_mul, zero_mul,
      show ell 0 = 0 from ContinuousLinearMap.ext fun v => by simp [ell_apply]] at this
  obtain ⟨C, hC⟩ := hSo.exists_is_const_of_fderiv_eq_zero isPreconnected_ball_diff
    (fun z hz => (hΦ0 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hΦ0 z hz).fderiv)
  have hEq : ∀ z ∈ S, E z = C + (H z).re + a.re * Real.log ‖z - c‖ := by
    intro z hz
    have := hC z hz
    simp only [hΦ] at this
    linarith
  -- `Re a = 0` from boundedness
  have hHc : ContinuousAt H c := (hH c (mem_ball_self hr0)).continuousAt
  have hre : a.re = 0 := by
    by_contra hne
    have hHb : ∀ᶠ z in 𝓝 c, |(H z).re| ≤ |(H c).re| + 1 := by
      have := (continuous_re.continuousAt.comp hHc).eventually
        (Metric.ball_mem_nhds ((H c).re) one_pos)
      filter_upwards [this] with z hz
      have hz' : |(H z).re - (H c).re| < 1 := by
        have := hz; rw [Real.dist_eq] at this; exact this
      have := abs_sub_abs_le_abs_sub (H z).re (H c).re
      linarith
    set B := (|M| + |C| + |(H c).re| + 1) / |a.re| with hB
    have hpos : 0 < |a.re| := abs_pos.2 hne
    -- a point at distance `t` with `log t < -B`
    have hlog : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.log t < -B :=
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-B))
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with t ht using ht
    have hHt : ∀ᶠ t : ℝ in 𝓝[>] 0, |(H (c + (t : ℂ))).re| ≤ |(H c).re| + 1 := by
      have hcont : Tendsto (fun t : ℝ => c + (t : ℂ)) (𝓝 0) (𝓝 c) := by
        have : Continuous fun t : ℝ => c + (t : ℂ) := by fun_prop
        simpa using this.tendsto 0
      exact (hcont.eventually hHb).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨hl, hts, hHt'⟩, ht0⟩ :=
      ((hlog.and (hsmall.and hHt)).and self_mem_nhdsWithin).exists
    have ht0' : (0 : ℝ) < t := ht0
    have hzS : c + (t : ℂ) ∈ S := by
      refine ⟨?_, fun h0 => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg ht0'.le]
        exact hts
      · have := congrArg (fun z => z - c) (mem_singleton_iff.1 h0)
        simp only [add_sub_cancel_left, sub_self, Complex.ofReal_eq_zero] at this
        linarith
    have hEz := hEq _ hzS
    have hMz := hM _ (hSρ hzS)
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0'.le] at hEz
    have key : |a.re| * |Real.log t| ≤ |M| + |C| + |(H c).re| + 1 := by
      rw [← abs_mul]
      have e : a.re * Real.log t = E (c + t) - C - (H (c + t)).re := by linarith
      rw [e]
      calc |E (c + t) - C - (H (c + t)).re| ≤ |E (c + t)| + |C| + |(H (c + t)).re| := by
            have h1 := abs_sub (E (c + t) - C) (H (c + t)).re
            have h2 := abs_sub (E (c + t)) C
            linarith
        _ ≤ |M| + |C| + |(H c).re| + 1 := by linarith [le_abs_self M]
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hlt : B < |Real.log t| := by
      rw [abs_of_neg (by linarith)]; linarith
    have : |M| + |C| + |(H c).re| + 1 < |a.re| * |Real.log t| := by
      calc |M| + |C| + |(H c).re| + 1 = |a.re| * B := by rw [hB]; field_simp
        _ < |a.re| * |Real.log t| := by gcongr
    linarith
  -- the limit
  refine ⟨C + (H c).re, ?_⟩
  have h1 : Tendsto (fun z => C + (H z).re) (𝓝[≠] c) (𝓝 (C + (H c).re)) :=
    ((continuous_re.continuousAt.comp hHc).const_add C).tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  have hmem : S ∈ 𝓝[≠] c := by
    rw [hS, Set.sdiff_eq, inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds c hr0)
  filter_upwards [hmem] with z hz
  rw [hEq z hz, hre, zero_mul, add_zero]

end IGBlueprint.Lib.HarmRemovable
