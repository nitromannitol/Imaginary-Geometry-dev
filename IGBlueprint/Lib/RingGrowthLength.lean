import IGBlueprint.Lib.RingGrowthGrow
import QuantumZipper.Proofs.Complex.JSArea
import InteractingSLE.Spec.Sobolev.CondMean

/-!
# Ring growth: a hull which comes near the circle has a small modulus

Each circle about the nearest boundary point, of radius between the distance `δ` and `1`, meets the hull, so it has an arc in
`ball 0 1 \ K` from the hull to the unit circle. Along it `log ‖f⁻¹‖` climbs from `-m` to `0`. Cauchy–Schwarz on the arc and
the area formula give `m * log (1 / δ) ≤ 2 π²`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

theorem hasDerivAt_log_norm {h : ℝ → ℂ} {h' : ℂ} {t : ℝ} (hh : HasDerivAt h h' t) (h0 : h t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖h s‖) (h' / h t).re t := by
  have h3 := (hh.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))).div_const 2
  have hfun : (fun s => Real.log ‖h s‖) = fun s => Real.log (‖h s‖ ^ 2) / 2 := by
    funext s
    rw [Real.log_pow]
    push_cast
    ring
  rw [hfun]
  refine h3.congr_deriv ?_
  have hsq : ‖h t‖ ^ 2 = Complex.normSq (h t) := Complex.sq_norm _
  have hre : (h' / h t).re = (h' * (starRingEnd ℂ) (h t)).re / Complex.normSq (h t) := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal, div_eq_mul_inv]
  rw [Complex.inner, hre, hsq]
  field_simp

theorem lintegral_Ioo_div {a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 ≤ c) :
    ∫⁻ r in Ioo a 1, ENNReal.ofReal (c / r) = ENNReal.ofReal (c * Real.log (1 / a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha1]
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha one_pos, div_eq_mul_inv]
  · refine (ContinuousOn.integrableOn_Icc (a := a) (b := 1) ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_const.div continuousOn_id fun s hs => (ha.trans_le hs.1).ne'
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => div_nonneg hc (ha.trans hs.1).le

theorem circleMap_zero_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  simp [circleMap, Complex.exp_mul_I]

theorem lintegral_ann_inv_sq {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∫⁻ w in Ann a 1, ENNReal.ofReal (1 / ‖w‖ ^ 2) = ENNReal.ofReal (2 * π * Real.log (1 / a)) := by
  have hU := isOpen_ann a 1
  have hpi := Real.pi_pos
  rw [← lintegral_indicator hU.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have hF : ∀ p : ℝ × ℝ, p ∈ polarCoord.target → ENNReal.ofReal p.1 •
      (Ann a 1).indicator (fun w => ENNReal.ofReal (1 / ‖w‖ ^ 2)) (Complex.polarCoord.symm p) =
      (Ioo a 1 ×ˢ univ).indicator (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1)) p := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hn : ‖circleMap 0 p.1 p.2‖ = p.1 := norm_circleMap_zero' hp0.le _
    rw [circleMap_zero_eq, smul_eq_mul]
    by_cases h : p.1 ∈ Ioo a 1
    · rw [indicator_of_mem (show circleMap 0 p.1 p.2 ∈ Ann a 1 from
        ⟨by rw [hn]; exact h.1, by rw [hn]; exact h.2⟩), indicator_of_mem
        (show p ∈ Ioo a 1 ×ˢ univ from ⟨h, mem_univ _⟩), hn, ← ENNReal.ofReal_mul hp0.le]
      congr 1
      field_simp
    · rw [indicator_of_notMem (fun h' : circleMap 0 p.1 p.2 ∈ Ann a 1 => h
        ⟨by rw [← hn]; exact h'.1, by rw [← hn]; exact h'.2⟩), mul_zero,
        indicator_of_notMem fun h' => h h'.1]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div measurable_fst)
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hF, polarCoord_target,
    setLIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), prod_inter_prod, univ_inter,
    inter_eq_left.2 (show Ioo a 1 ⊆ Ioi 0 from fun x hx => ha.trans hx.1), Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_div ha ha1.le zero_le_one, one_mul,
    ← ENNReal.ofReal_mul (Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith))]
  congr 1
  ring

theorem norm_sq_one_sub_circleMap (ρ θ : ℝ) :
    ‖1 - circleMap 0 ρ θ‖ ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := by
  have h : circleMap 0 ρ θ = (ρ * Real.cos θ : ℝ) + (ρ * Real.sin θ : ℝ) * Complex.I := by
    simp [circleMap, Complex.exp_mul_I]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, h]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem goalLength : GoalLength := by
  intro K m f hK hf b hbK hb2
  have hpi := Real.pi_pos
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 (hK.sub hbK)
  set δ := 1 - ‖b‖ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < 1 := by rw [hδ]; linarith
  have hb0 : (‖b‖ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith
  set c : ℂ := b / ‖b‖ with hc
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_div, Complex.norm_real, norm_norm, div_self (by linarith : ‖b‖ ≠ 0)]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc1
    exact zero_ne_one hc1
  have hbc : ‖b - c‖ = δ := by
    have h1 : b - c = ((‖b‖ - 1 : ℝ) : ℂ) * c := by
      have h2 : (‖b‖ : ℂ) * c = b := by rw [hc, mul_div_cancel₀ _ hb0]
      push_cast
      rw [sub_mul, one_mul, h2]
    rw [h1, norm_mul, hc1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), hδ, neg_sub]
  set a := Real.exp (-m) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith [hf.pos])
  have hloga : Real.log (1 / a) = m := by rw [one_div, Real.log_inv, ha, Real.log_exp, neg_neg]
  set U := ball (0 : ℂ) 1 \ K with hU
  have hUo : IsOpen U := isOpen_ball.sdiff hK.compact.isClosed
  set e0 := Function.invFunOn f (Ann a 1) with he0
  have he0d : DifferentiableOn ℂ e0 U := differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij
  have he0b : BijOn e0 U (Ann a 1) := hf.bij.symm hf.bij.invOn_invFunOn.symm
  set H : ℂ → ℂ := fun w => c * (1 - w) with hH
  have hHc : Continuous H := by fun_prop
  set V := H ⁻¹' U with hV
  have hVo : IsOpen V := hUo.preimage hHc
  have hHinv : ∀ z, H (1 - z / c) = z := fun z => by
    simp only [hH]
    rw [sub_sub_cancel, mul_div_cancel₀ _ hc0]
  have hHb : BijOn H V U := by
    refine ⟨fun w hw => hw, fun x _ y _ h => ?_, fun z hz => ⟨1 - z / c, ?_, hHinv z⟩⟩
    · exact sub_right_injective (mul_left_cancel₀ hc0 h)
    · show H (1 - z / c) ∈ U
      rwa [hHinv z]
  set k : ℂ → ℂ := e0 ∘ H with hk
  have hkd : DifferentiableOn ℂ k V :=
    he0d.comp (Differentiable.differentiableOn (by fun_prop)) hHb.mapsTo
  have hkb : BijOn k V (Ann a 1) := he0b.comp hHb
  have hfk : ∀ w ∈ V, f (k w) = H w := fun w hw => hf.bij.surjOn.rightInvOn_invFunOn (hHb.mapsTo hw)
  have hk0 : ∀ w ∈ V, k w ≠ 0 := fun w hw => norm_pos_iff.1 (ha0.trans (hkb.mapsTo hw).1)
  set F : ℂ → ℂ := fun w => deriv k w / k w with hF
  have hFc : ContinuousOn F V := (hkd.deriv hVo).continuousOn.div hkd.continuousOn hk0
  set Φ : ℂ → ℝ≥0∞ := V.indicator fun w => ENNReal.ofReal ‖F w‖ with hΦ
  have hΦm : Measurable Φ := by
    classical
    have h := ContinuousOn.measurable_piecewise (s := V) (f := fun w => ENNReal.ofReal ‖F w‖) (g := fun _ => 0)
      (ENNReal.continuous_ofReal.comp_continuousOn hFc.norm) continuousOn_const hVo.measurableSet
    exact h
  -- the area
  have harea : ∫⁻ w, Φ w ^ 2 = ENNReal.ofReal (2 * π * m) := by
    have h1 : ∫⁻ w, Φ w ^ 2 = ∫⁻ w in V, ENNReal.ofReal ‖F w‖ ^ 2 := by
      rw [← lintegral_indicator hVo.measurableSet]
      refine lintegral_congr fun w => ?_
      by_cases h : w ∈ V
      · rw [hΦ, indicator_of_mem h, indicator_of_mem h]
      · rw [hΦ, indicator_of_notMem h, indicator_of_notMem h, zero_pow two_ne_zero]
    set E := Function.invFunOn k V with hE
    have hEd : DifferentiableOn ℂ E (Ann a 1) := differentiableOn_inv hVo hkd hkb
    have hEb : BijOn E (Ann a 1) V := hkb.symm hkb.invOn_invFunOn.symm
    have hfd : ∀ z ∈ Ann a 1, HasFDerivWithinAt E (fderiv ℝ E z) (Ann a 1) z := fun z hz =>
      ((hEd.differentiableAt ((isOpen_ann _ _).mem_nhds hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    have h2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure ℂ) (isOpen_ann a 1).measurableSet
      hfd hEb.injOn (fun w => ENNReal.ofReal ‖F w‖ ^ 2)
    rw [hEb.image_eq] at h2
    rw [h1, h2, ← hloga, ← lintegral_ann_inv_sq ha0 ha1]
    refine setLIntegral_congr_fun (isOpen_ann a 1).measurableSet fun z hz => ?_
    have hEz := hEd.differentiableAt ((isOpen_ann a 1).mem_nhds hz)
    have hzV := hEb.mapsTo hz
    have hkE : k (E z) = z := hkb.surjOn.rightInvOn_invFunOn hz
    have hmul : deriv k (E z) * deriv E z = 1 := by
      have h3 := ((hkd.differentiableAt (hVo.mem_nhds hzV)).hasDerivAt).comp z hEz.hasDerivAt
      have h4 : HasDerivAt (k ∘ E) 1 z := by
        refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_ann a 1).mem_nhds hz] with y hy
        exact hkb.surjOn.rightInvOn_invFunOn hy
      exact h3.unique h4
    have h5 : ‖deriv E z‖ * ‖F (E z)‖ = 1 / ‖z‖ := by
      simp only [hF, hkE]
      rw [norm_div, ← mul_div_assoc, mul_comm ‖deriv E z‖, ← norm_mul, hmul, norm_one]
    show ENNReal.ofReal |(fderiv ℝ E z).det| * ENNReal.ofReal ‖F (E z)‖ ^ 2 = _
    rw [QuantumZipper.abs_det_fderiv_eq_normSq hEz, ← ENNReal.ofReal_pow (norm_nonneg (F (E z))),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, h5, div_pow, one_pow]
  -- one circle
  have hcircle : ∀ ρ ∈ Ioo δ 1, ENNReal.ofReal (m ^ 2 / π / ρ) ≤
      ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 ρ θ) ^ 2 := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hδ0.trans hρ.1
    set α := Real.arccos (ρ / 2) with hα
    have hα2 : α < π / 2 := Real.arccos_lt_pi_div_two.2 (by linarith)
    have hα0 : 0 ≤ α := Real.arccos_nonneg _
    have hcosα : Real.cos α = ρ / 2 := Real.cos_arccos (by linarith) (by linarith [hρ.2])
    have hcos : ∀ θ ∈ Ioo (-α) α, ρ / 2 < Real.cos θ := by
      intro θ hθ
      rw [← hcosα, ← Real.cos_abs θ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_lt.2 hθ)
    have hnorm : ∀ θ : ℝ, ‖H (circleMap 0 ρ θ)‖ ^ 2 = 1 - 2 * ρ * Real.cos θ + ρ ^ 2 := fun θ => by
      simp only [hH]
      rw [norm_mul, hc1, one_mul, norm_sq_one_sub_circleMap]
    have hVcos : ∀ θ : ℝ, circleMap 0 ρ θ ∈ V → ρ / 2 < Real.cos θ := by
      intro θ h
      have h1 : ‖H (circleMap 0 ρ θ)‖ < 1 := mem_ball_zero_iff.1 h.1
      have h2 : ‖H (circleMap 0 ρ θ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (H (circleMap 0 ρ θ))]
      rw [hnorm] at h2
      nlinarith
    obtain ⟨z, hzK, hzc⟩ : ∃ z ∈ K, ‖z - c‖ = ρ := by
      have h := hK.conn.isPreconnected.intermediate_value hbK hK.zero
        (f := fun z => ‖z - c‖) (by fun_prop)
      exact h ⟨hbc.symm ▸ hρ.1.le, by rw [zero_sub, norm_neg, hc1]; exact hρ.2.le⟩
    set w0 : ℂ := 1 - z / c with hw0
    have hw0n : ‖w0‖ = ρ := by
      have : w0 = (c - z) / c := by rw [hw0, sub_div, div_self hc0]
      rw [this, norm_div, hc1, div_one, norm_sub_rev, hzc]
    set θ0 := Complex.arg w0 with hθ0
    have hcm0 : circleMap 0 ρ θ0 = w0 := by
      rw [← hw0n]
      simp [circleMap, hθ0, Complex.norm_mul_exp_arg_mul_I]
    have hgθ0 : H (circleMap 0 ρ θ0) = z := by rw [hcm0]; exact hHinv z
    have hθ0α : |θ0| < α := by
      have h1 : ‖H (circleMap 0 ρ θ0)‖ ^ 2 < 1 := by
        rw [hgθ0]
        have := mem_ball_zero_iff.1 (hK.sub hzK)
        nlinarith [norm_nonneg z]
      rw [hnorm] at h1
      have h2 : Real.cos α < Real.cos |θ0| := by
        rw [Real.cos_abs, hcosα]
        nlinarith
      by_contra h
      exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi hα0 (Complex.abs_arg_le_pi w0) (not_lt.1 h)) (not_le.2 h2)
    have hgc : Continuous fun θ => H (circleMap 0 ρ θ) := by
      refine hHc.comp ?_
      unfold circleMap
      fun_prop
    set S := Icc θ0 α ∩ (fun θ => H (circleMap 0 ρ θ)) ⁻¹' K with hS
    have hSc : IsCompact S := isCompact_Icc.inter_right (hK.compact.isClosed.preimage hgc)
    have hSne : S.Nonempty :=
      ⟨θ0, ⟨le_rfl, (abs_lt.1 hθ0α).2.le⟩, show H (circleMap 0 ρ θ0) ∈ K from hgθ0 ▸ hzK⟩
    set θ1 := sSup S with hθ1
    have hθ1S : θ1 ∈ S := hSc.sSup_mem hSne
    have hθ1α : θ1 < α := by
      refine lt_of_le_of_ne hθ1S.1.2 fun h => ?_
      have h1 : ‖H (circleMap 0 ρ α)‖ < 1 := mem_ball_zero_iff.1 (hK.sub (h ▸ hθ1S.2))
      have h2 : ‖H (circleMap 0 ρ α)‖ ^ 2 = 1 := by rw [hnorm, hcosα]; ring
      nlinarith [norm_nonneg (H (circleMap 0 ρ α))]
    have hθ1low : -α < θ1 := (abs_lt.1 hθ0α).1.trans_le hθ1S.1.1
    have harc : ∀ θ ∈ Ioo θ1 α, circleMap 0 ρ θ ∈ V := by
      intro θ hθ
      have hθI : θ ∈ Ioo (-α) α := ⟨hθ1low.trans hθ.1, hθ.2⟩
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · have h1 : ‖H (circleMap 0 ρ θ)‖ ^ 2 < 1 := by
          rw [hnorm]
          nlinarith [hcos θ hθI]
        nlinarith [norm_nonneg (H (circleMap 0 ρ θ))]
      · have hθS : θ ∈ S := ⟨⟨hθ1S.1.1.trans hθ.1.le, hθ.2.le⟩, h⟩
        exact not_le.2 hθ.1 (le_csSup hSc.bddAbove hθS)
    set L : ℝ → ℝ := fun θ => Real.log ‖k (circleMap 0 ρ θ)‖ with hL
    set L' : ℝ → ℝ := fun θ =>
      (deriv k (circleMap 0 ρ θ) * (circleMap 0 ρ θ * Complex.I) / k (circleMap 0 ρ θ)).re with hL'
    have hcmc : Continuous fun θ => circleMap 0 ρ θ := by
      unfold circleMap
      fun_prop
    have hLd : ∀ θ ∈ Ioo θ1 α, HasDerivAt L (L' θ) θ := by
      intro θ hθ
      have hv := harc θ hθ
      exact hasDerivAt_log_norm
        (((hkd.differentiableAt (hVo.mem_nhds hv)).hasDerivAt).comp θ (hasDerivAt_circleMap 0 ρ θ)) (hk0 _ hv)
    have hL'b : ∀ θ : ℝ, L' θ ≤ ρ * ‖F (circleMap 0 ρ θ)‖ := by
      intro θ
      refine (Complex.re_le_norm _).trans_eq ?_
      simp only [hF]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero' hρ0.le, norm_div]
      ring
    have hright : Tendsto L (𝓝[<] α) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨r, hr, h⟩ := hf.back (Real.exp (-ε)) (Real.exp_lt_one_iff.2 (by linarith))
      have hg1 : ‖H (circleMap 0 ρ α)‖ = 1 := by
        have h2 : ‖H (circleMap 0 ρ α)‖ ^ 2 = 1 := by rw [hnorm, hcosα]; ring
        nlinarith [norm_nonneg (H (circleMap 0 ρ α))]
      have hev : ∀ᶠ θ in 𝓝[<] α, r < ‖H (circleMap 0 ρ θ)‖ :=
        (hgc.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (hg1.symm ▸ hr)
      filter_upwards [hev, Ioo_mem_nhdsLT hθ1α] with θ h1 hθ
      have hv := harc θ hθ
      have hkA := hkb.mapsTo hv
      have h2 := h _ hkA (by rw [hfk _ hv]; exact h1)
      have h3 := Real.log_lt_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      have h4 : L θ < 0 := Real.log_neg (norm_pos_iff.2 (hk0 _ hv)) hkA.2
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨h3, h4.trans hε⟩
    have hleft : Tendsto L (𝓝[>] θ1) (𝓝 (-m)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hg1 : ‖H (circleMap 0 ρ θ1)‖ < 1 := mem_ball_zero_iff.1 (hK.sub hθ1S.2)
      set η := (1 - ‖H (circleMap 0 ρ θ1)‖) / 2 with hη
      have hη0 : 0 < η := by rw [hη]; linarith
      obtain ⟨ρ0, hρ00, h⟩ := hf.out η hη0
      set a' := Real.exp (-m + ε) with ha'
      have haa' : a < a' := Real.exp_lt_exp.2 (by linarith)
      set C := closedBall (0 : ℂ) ρ0 \ ball 0 a' with hC
      have hCA : C ⊆ Ann a 1 := fun w hw =>
        ⟨haa'.trans_le (not_lt.1 fun h => hw.2 (mem_ball_zero_iff.2 h)),
          (mem_closedBall_zero_iff.1 hw.1).trans_lt hρ00⟩
      have hfC : IsCompact (f '' C) :=
        ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn (hf.diff.continuousOn.mono hCA)
      have hnot : H (circleMap 0 ρ θ1) ∉ f '' C := by
        rintro ⟨w, hw, he⟩
        exact (hf.bij.mapsTo (hCA hw)).2 (he ▸ hθ1S.2)
      have hev1 : ∀ᶠ θ in 𝓝[>] θ1, H (circleMap 0 ρ θ) ∉ f '' C :=
        (hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_mem
          (hfC.isClosed.isOpen_compl.mem_nhds hnot)
      have hev2 : ∀ᶠ θ in 𝓝[>] θ1, ‖H (circleMap 0 ρ θ)‖ < 1 - η :=
        (hgc.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by rw [hη]; linarith)
      filter_upwards [hev1, hev2, Ioo_mem_nhdsGT hθ1α] with θ h1 h2 hθ
      have hv := harc θ hθ
      have hkA := hkb.mapsTo hv
      have h3 : ‖k (circleMap 0 ρ θ)‖ ≤ ρ0 := by
        by_contra hc'
        have h4 := h _ hkA (not_le.1 hc')
        rw [hfk _ hv] at h4
        linarith
      have h5 : ‖k (circleMap 0 ρ θ)‖ < a' := by
        by_contra hc'
        exact h1 ⟨_, ⟨mem_closedBall_zero_iff.2 h3, fun h => hc' (mem_ball_zero_iff.1 h)⟩, hfk _ hv⟩
      have h6 := Real.log_lt_log (norm_pos_iff.2 (hk0 _ hv)) h5
      rw [ha', Real.log_exp] at h6
      have h7 := Real.log_lt_log ha0 hkA.1
      rw [ha, Real.log_exp] at h7
      rw [Real.dist_eq, abs_lt]
      change -ε < L θ - -m ∧ L θ - -m < ε
      change -m < L θ at h7
      change L θ < -m + ε at h6
      constructor <;> linarith
    set J := ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 ρ θ) with hJ
    have hstep : ∀ ε > 0, ENNReal.ofReal (m - 2 * ε) ≤ ENNReal.ofReal ρ * J := by
      intro ε hε
      set mid := (θ1 + α) / 2 with hmid
      have hmid1 : θ1 < mid := by rw [hmid]; linarith
      have hmid2 : mid < α := by rw [hmid]; linarith
      obtain ⟨s, hs1, hs2⟩ := ((Metric.tendsto_nhds.1 hleft ε hε).and (Ioo_mem_nhdsGT hmid1)).exists
      obtain ⟨t, ht1, ht2⟩ := ((Metric.tendsto_nhds.1 hright ε hε).and (Ioo_mem_nhdsLT hmid2)).exists
      rw [Real.dist_eq, abs_lt] at hs1 ht1
      have hst : s ≤ t := (hs2.2.trans ht2.1).le
      have hsub : Icc s t ⊆ Ioo θ1 α := fun x hx => ⟨hs2.1.trans_le hx.1, hx.2.trans_lt ht2.2⟩
      have hFθ : ContinuousOn (fun θ => F (circleMap 0 ρ θ)) (Icc s t) :=
        hFc.comp hcmc.continuousOn fun x hx => harc x (hsub hx)
      have hL'c : ContinuousOn L' (Icc s t) := by
        have h1 : ContinuousOn (fun θ => (F (circleMap 0 ρ θ) * (circleMap 0 ρ θ * Complex.I)).re) (Icc s t) :=
          Complex.continuous_re.comp_continuousOn (hFθ.mul (hcmc.mul continuous_const).continuousOn)
        refine h1.congr fun θ _ => ?_
        simp only [hL', hF]
        ring_nf
      have hftc : ∫ θ in s..t, L' θ = L t - L s := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
        · rw [uIcc_of_le hst] at hx
          exact hLd x (hsub hx)
        · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst])
      have hGc : ContinuousOn (fun θ => ρ * ‖F (circleMap 0 ρ θ)‖) (Icc s t) := continuousOn_const.mul hFθ.norm
      have hle : m - 2 * ε ≤ ∫ θ in s..t, ρ * ‖F (circleMap 0 ρ θ)‖ := by
        have h1 : ∫ θ in s..t, L' θ ≤ ∫ θ in s..t, ρ * ‖F (circleMap 0 ρ θ)‖ :=
          intervalIntegral.integral_mono_on hst (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst]))
            (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst])) fun θ _ => hL'b θ
        rw [hftc] at h1
        linarith
      refine (ENNReal.ofReal_le_ofReal hle).trans ?_
      have hint : IntegrableOn (fun θ => ρ * ‖F (circleMap 0 ρ θ)‖) (Ioc s t) :=
        (hGc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun θ => mul_nonneg hρ0.le (norm_nonneg _))]
      simp only [ENNReal.ofReal_mul hρ0.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ?_ _
      have h1 : ∫⁻ θ in Ioc s t, ENNReal.ofReal ‖F (circleMap 0 ρ θ)‖ = ∫⁻ θ in Ioc s t, Φ (circleMap 0 ρ θ) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        have hv : circleMap 0 ρ θ ∈ V := harc θ (hsub (Ioc_subset_Icc_self hθ))
        rw [hΦ, indicator_of_mem hv]
      rw [h1]
      refine lintegral_mono_set fun θ hθ => ?_
      have h2 := hsub (Ioc_subset_Icc_self hθ)
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have hmJ : ENNReal.ofReal m ≤ ENNReal.ofReal ρ * J := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (m - 2 * ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal m)) := by
        have h2 : Continuous fun ε : ℝ => ENNReal.ofReal (m - 2 * ε) :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        have h3 := h2.tendsto 0
        rw [mul_zero, sub_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε using hstep ε hε
    have hcs : J ^ 2 ≤ ENNReal.ofReal π * ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 ρ θ) ^ 2 := by
      set χ : ℝ → ℝ≥0∞ := (Ioo (-(π / 2)) (π / 2)).indicator 1 with hχ
      have hχm : Measurable χ := measurable_one.indicator measurableSet_Ioo
      have h1 : J = ∫⁻ θ in Ioo (-π) π, χ θ * Φ (circleMap 0 ρ θ) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
        by_cases h : circleMap 0 ρ θ ∈ V
        · have h2 := hVcos θ h
          have h3 : |θ| < π / 2 := by
            by_contra h4
            have h5 : Real.cos |θ| ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h4)
              (by have := abs_lt.2 (show -π < θ ∧ θ < π from hθ); linarith)
            rw [Real.cos_abs] at h5
            linarith
          have h6 : θ ∈ Ioo (-(π / 2)) (π / 2) := abs_lt.1 h3
          rw [hχ, indicator_of_mem h6, Pi.one_apply, one_mul]
        · rw [hΦ, indicator_of_notMem h, mul_zero]
      have h2 := InteractingSLE.Sobolev.sq_lintegral_mul_le' (volume.restrict (Ioo (-π) π)) (f := χ)
        (g := fun θ => Φ (circleMap 0 ρ θ)) hχm.aemeasurable (hΦm.comp hcmc.measurable).aemeasurable
      rw [← h1] at h2
      refine h2.trans (mul_le_mul_left ?_ _)
      have h3 : ∀ θ, χ θ ^ 2 = χ θ := fun θ => by
        by_cases h : θ ∈ Ioo (-(π / 2)) (π / 2)
        · simp [hχ, indicator_of_mem h]
        · simp [hχ, indicator_of_notMem h]
      simp only [h3]
      rw [hχ, lintegral_indicator_one measurableSet_Ioo]
      refine (Measure.restrict_apply_le _ _).trans_eq ?_
      rw [Real.volume_Ioo]
      congr 1
      ring
    set Q := ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 ρ θ) ^ 2 with hQ
    have h1 : ENNReal.ofReal (m ^ 2) ≤ ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal π * Q) := by
      rw [ENNReal.ofReal_pow hf.pos.le, ENNReal.ofReal_pow hρ0.le]
      refine (pow_le_pow_left₀ bot_le hmJ 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_right hcs _
    have hpr : 0 ≤ (π * ρ)⁻¹ := by positivity
    have h2 := mul_le_mul_right h1 (ENNReal.ofReal (π * ρ)⁻¹)
    rw [← ENNReal.ofReal_mul hpr, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hpr,
      ← ENNReal.ofReal_mul (by positivity)] at h2
    have e1 : (π * ρ)⁻¹ * m ^ 2 = m ^ 2 / π / ρ := by field_simp
    have e2 : (π * ρ)⁻¹ * ρ ^ 2 * π = ρ := by field_simp
    rwa [e1, e2] at h2
  -- all circles
  have hpolar : ∫⁻ ρ in Ioo δ 1, ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, Φ (circleMap 0 ρ θ) ^ 2
      ≤ ∫⁻ w, Φ w ^ 2 := by
    have hm2 : Measurable fun p : ℝ × ℝ => Φ (circleMap 0 p.1 p.2) ^ 2 := by
      have h : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
        unfold circleMap
        fun_prop
      exact (hΦm.comp h.measurable).pow_const 2
    have hm3 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * Φ (circleMap 0 p.1 p.2) ^ 2 :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul hm2
    rw [← Complex.lintegral_comp_polarCoord_symm fun w => Φ w ^ 2, polarCoord_target]
    simp only [circleMap_zero_eq, smul_eq_mul]
    refine le_trans ?_ (lintegral_mono_set (show Ioo δ 1 ×ˢ Ioo (-π) π ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π from
      prod_mono (fun x hx => hδ0.trans hx.1) Subset.rfl))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm3.aemeasurable]
    exact lintegral_mono fun ρ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).ge
  have hfinal : ENNReal.ofReal (m ^ 2 / π * Real.log (1 / δ)) ≤ ENNReal.ofReal (2 * π * m) := by
    rw [← harea, ← lintegral_Ioo_div hδ0 hδ1.le (by positivity)]
    exact (setLIntegral_mono' measurableSet_Ioo hcircle).trans hpolar
  have h1 := (ENNReal.ofReal_le_ofReal_iff (mul_pos (mul_pos two_pos hpi) hf.pos).le).1 hfinal
  have h2 : m * Real.log (1 / δ) ≤ 2 * π ^ 2 := by
    have h3 : m ^ 2 / π * Real.log (1 / δ) = m / π * (m * Real.log (1 / δ)) := by ring
    have h4 : 2 * π * m = m / π * (2 * π ^ 2) := by field_simp
    rw [h3, h4] at h1
    exact le_of_mul_le_mul_left h1 (div_pos hf.pos hpi)
  have h3 : Real.log (1 / (2 * (1 - ‖b‖))) ≤ Real.log (1 / δ) := by
    rw [← hδ]
    refine Real.log_le_log (by positivity) ?_
    exact one_div_le_one_div_of_le hδ0 (by linarith)
  exact (mul_le_mul_of_nonneg_left h3 hf.pos.le).trans h2

end IGBlueprint.Lib.RingGrowth
