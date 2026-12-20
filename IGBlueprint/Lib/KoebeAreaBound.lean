import IGBlueprint.Lib.KoebeAreaAnnulus
import IGBlueprint.Lib.KoebeAreaEnergy
import IGBlueprint.Lib.KoebeBieberbach
import IGBlueprint.Lib.KoebeRadius

/-! The first exterior area coefficient bound for the odd square-root transform. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex
open scoped ENNReal

namespace IGBlueprint.Lib.KoebeAreaBound

open KoebeArea KoebeAreaAnnulus

private theorem polar_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  simp

private theorem integral_annulus {f : ℂ → ℝ} {a R : ℝ} (ha : 0 < a) (hR : a ≤ R)
    (hf : ContinuousOn f {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ R}) :
    ∫ z in annulus a R, f z =
      ∫ r in a..R, r * ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ) := by
  let S : Set (ℝ × ℝ) := Ioo a R ×ˢ Ioo (-Real.pi) Real.pi
  let g : ℝ × ℝ → ℝ := fun p => p.1 * f (circleMap 0 p.1 p.2)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : S ⊆ (Ioi (0 : ℝ)) ×ˢ Ioo (-Real.pi) Real.pi :=
    fun _ hp => ⟨ha.trans hp.1.1, hp.2⟩
  have hPoint : ∀ p ∈ (Ioi (0 : ℝ)) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (annulus a R).indicator f (Complex.polarCoord.symm p) = S.indicator g p := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have he : Complex.polarCoord.symm p ∈ annulus a R ↔ p ∈ S := by
      rw [polar_eq_circleMap]
      change (a < ‖circleMap 0 p.1 p.2‖ ∧ ‖circleMap 0 p.1 p.2‖ < R) ↔ _
      rw [norm_circleMap_zero, abs_of_pos hp0]
      exact ⟨fun h => ⟨h, hp.2⟩, fun h => h.1⟩
    by_cases h : p ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (he.mpr h), polar_eq_circleMap]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (he.not.mpr h), smul_zero]
  have hEuler : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    simp only [circleMap_zero]
    fun_prop
  have hInt : IntegrableOn g S := by
    have hmap : MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2)
        (Icc a R ×ˢ Icc (-Real.pi) Real.pi) {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
      intro p hp
      simpa [norm_circleMap_zero, abs_of_nonneg (ha.le.trans hp.1.1)] using hp.1
    have hc : ContinuousOn g (Icc a R ×ˢ Icc (-Real.pi) Real.pi) :=
      continuous_fst.continuousOn.mul (hf.comp hEuler.continuousOn hmap)
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator (isOpen_annulus a R).measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 • (annulus a R).indicator f (Complex.polarCoord.symm p)) = _
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, S.indicator g p :=
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hPoint
    _ = ∫ p in S, g p := by rw [setIntegral_indicator hS, inter_eq_right.mpr hsub]
    _ = ∫ r in Ioo a R, r * ∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ) := by
      rw [Measure.volume_eq_prod] at hInt ⊢
      rw [setIntegral_prod g hInt]
      simp_rw [g, integral_const_mul]
    _ = _ := by
      simp_rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le
        (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

private theorem volume_image_annulus_lower {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 1)
    (hFd : DifferentiableOn ℂ (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖})
    (hFi : InjOn (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖})
    {a R : ℝ} (ha : 1 < a) (hR : a ≤ R) :
    Real.pi * (R ^ 2 - a ^ 2 + ‖deriv h 0‖ ^ 2 * (a⁻¹ ^ 2 - R⁻¹ ^ 2)) ≤
      (volume ((fun z => z * h (z⁻¹ ^ 2)) '' annulus a R)).toReal := by
  let F : ℂ → ℂ := fun z => z * h (z⁻¹ ^ 2)
  let b := ‖deriv h 0‖
  let E : ℂ → ℝ := fun z => ‖deriv F z‖ ^ 2
  have ha0 : 0 < a := by linarith
  have hext : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  let K : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hKsub : K ⊆ {z : ℂ | 1 < ‖z‖} := fun _ hz => ha.trans_le hz.1
  have hKclosed : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hKclosed
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)
  have hSK : annulus a R ⊆ K := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have hEc : ContinuousOn E K := ((hFd.deriv hext).continuousOn.mono hKsub).norm.pow 2
  have hEint : IntegrableOn E (annulus a R) (volume : Measure ℂ) :=
    (hEc.integrableOn_compact hK).mono_set hSK
  have hEpos : 0 ≤ᵐ[volume.restrict (annulus a R)] E := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hV :
      (volume (F '' annulus a R)).toReal = ∫ z in annulus a R, E z := by
    rw [volume_image_eq_lintegral hext hFd (isOpen_annulus a R).measurableSet
      (hSK.trans hKsub) (hFi.mono (hSK.trans hKsub)),
      ← ofReal_integral_eq_lintegral_ofReal hEint hEpos,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hEpos)]
  rw [hV, integral_annulus ha0 hR hEc]
  let G : ℝ → ℝ := fun r => 2 * Real.pi * (r + b ^ 2 * r ^ (-3 : ℤ))
  have hGint : IntervalIntegrable G volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    exact continuousOn_const.mul (continuousOn_id.add (continuousOn_const.mul
      (continuousOn_id.zpow₀ (-3) fun r hr => Or.inl (ha0.trans_le hr.1).ne')))
  have hFint : IntervalIntegrable (fun r => r * ∫ θ in -Real.pi..Real.pi, E (circleMap 0 r θ))
      volume a R := by
    have hv : IntegrableOn (fun p : ℝ × ℝ => p.1 * E (circleMap 0 p.1 p.2))
        (Icc a R ×ˢ Icc (-Real.pi) Real.pi) := by
      have hEuler : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
        simp only [circleMap_zero]
        fun_prop
      have hm : MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2)
          (Icc a R ×ˢ Icc (-Real.pi) Real.pi) K := by
        intro p hp
        change a ≤ ‖circleMap 0 p.1 p.2‖ ∧ ‖circleMap 0 p.1 p.2‖ ≤ R
        rw [norm_circleMap_zero, abs_of_nonneg (ha0.le.trans hp.1.1)]
        exact ⟨hp.1.1, hp.1.2⟩
      have hc := continuous_fst.continuousOn.mul (hEc.comp hEuler.continuousOn hm)
      exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod := hv.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    simpa only [intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),
      integral_const_mul, IntegrableOn] using hprod.integral_prod_left
  have hmono : (∫ r in a..R, G r) ≤
      ∫ r in a..R, r * ∫ θ in -Real.pi..Real.pi, E (circleMap 0 r θ) := by
    refine intervalIntegral.integral_mono_on hR hGint hFint fun r hr => ?_
    have hr1 := ha.trans_le hr.1
    have hr0 : 0 < r := by linarith
    have henergy := KoebeAreaEnergy.circle_derivative_energy hd h0 hr1
    have hmul := mul_le_mul_of_nonneg_left henergy hr0.le
    refine le_trans ?_ hmul
    apply le_of_eq
    dsimp [G]
    rw [show (-3 : ℤ) = -(3 : ℤ) from rfl, zpow_neg]
    field_simp [hr0.ne']
    ring
  refine le_trans (le_of_eq ?_) hmono
  have hinvInt : ∫ r in a..R, r ^ (-3 : ℤ) = (a⁻¹ ^ 2 - R⁻¹ ^ 2) / 2 := by
    rw [integral_zpow (Or.inr ⟨by decide, by rw [uIcc_of_le hR]; exact fun h => (ha0.not_ge h.1)⟩)]
    norm_num [zpow_neg]
    ring
  have hlin : IntervalIntegrable (fun r : ℝ => r) volume a R := continuous_id.intervalIntegrable _ _
  have hneg : IntervalIntegrable (fun r : ℝ => r ^ (-3 : ℤ)) volume a R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    exact continuousOn_id.zpow₀ (-3) fun r hr => Or.inl (ha0.trans_le hr.1).ne'
  rw [show G = fun r : ℝ => 2 * Real.pi * (r + b ^ 2 * r ^ (-3 : ℤ)) from rfl,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hlin (hneg.const_mul _),
    intervalIntegral.integral_const_mul, integral_id, hinvInt]
  ring

/-- Comparing upper and lower annular areas gives the first exterior coefficient bound.
The leading term of each area is `π * R^2`; subtract it before sending the outer radius to
infinity. -/
theorem norm_first_exterior_coefficient_le_one (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 1)
    (hFd : DifferentiableOn ℂ (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖})
    (hFi : InjOn (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖}) :
    ‖deriv h 0‖ ≤ 1 := by
  let F : ℂ → ℂ := fun z => z * h (z⁻¹ ^ 2)
  let b := ‖deriv h 0‖
  have hle : ∀ a : ℝ, 1 < a → b ≤ a ^ 2 := by
    intro a ha
    have ha0 : 0 < a := by linarith
    obtain ⟨C, hC, hub⟩ := eventually_corrected_image_subset hd h0 hFd hFi ha
    let q : ℝ → ℝ := fun R => -a ^ 2 + b ^ 2 * (a⁻¹ ^ 2 - R⁻¹ ^ 2)
    have hev : ∀ᶠ R in atTop,
        q R - b ^ 2 * R⁻¹ ^ 2 - q R * b ^ 2 * R⁻¹ ^ 4 ≤
        2 * C * R⁻¹ ^ 2 + C ^ 2 * R⁻¹ ^ 6 := by
      filter_upwards [hub, eventually_ge_atTop a] with R ⟨hRp, hc, hsub⟩ hR
      let c := deriv h 0 / (R : ℂ) ^ 2
      let d := 1 - b ^ 2 / R ^ 4
      have hc' : ‖c‖ = b / R ^ 2 := by
        simp [c, b, norm_pow, Real.norm_of_nonneg hRp.le]
      have hdet : LinearMap.det (KoebeArea.ellipseCorrection c) = d := by
        rw [KoebeArea.det_ellipseCorrection, hc', div_pow, ← pow_mul]
      have hd0 : 0 < d := by
        have h := norm_nonneg c
        change ‖c‖ < 1 at hc
        rw [← hdet, KoebeArea.det_ellipseCorrection]
        nlinarith
      have hU0 : 0 ≤ R + C / R ^ 3 := by positivity
      have hV := measure_mono (μ := (volume : Measure ℂ)) hsub
      rw [Measure.addHaar_image_linearMap, hdet, abs_of_pos hd0, Complex.volume_closedBall,
        ← ENNReal.ofReal_pow hU0, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (sq_nonneg _)] at hV
      have hVreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd0.le,
        ENNReal.toReal_ofReal (by positivity)] at hVreal
      have hlo := volume_image_annulus_lower hd h0 hFd hFi ha hR
      have hmain : (R ^ 2 + q R) * d ≤ (R + C / R ^ 3) ^ 2 := by
        apply le_of_mul_le_mul_left _ Real.pi_pos
        calc
          Real.pi * ((R ^ 2 + q R) * d) =
              d * (Real.pi * (R ^ 2 - a ^ 2 + b ^ 2 * (a⁻¹ ^ 2 - R⁻¹ ^ 2))) := by
            unfold q
            ring
          _ ≤ d * (volume (F '' annulus a R)).toReal := mul_le_mul_of_nonneg_left hlo hd0.le
          _ ≤ _ := by simpa only [mul_comm Real.pi] using hVreal
      have hl : (R ^ 2 + q R) * d - R ^ 2 =
          q R - b ^ 2 * R⁻¹ ^ 2 - q R * b ^ 2 * R⁻¹ ^ 4 := by
        unfold d
        field_simp [hRp.ne']
        ring
      have hu : (R + C / R ^ 3) ^ 2 - R ^ 2 =
          2 * C * R⁻¹ ^ 2 + C ^ 2 * R⁻¹ ^ 6 := by
        field_simp [hRp.ne']
        ring
      rw [← hl, ← hu]
      exact sub_le_sub_right hmain _
    have hx : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hq : Tendsto q atTop (𝓝 (-a ^ 2 + b ^ 2 * a⁻¹ ^ 2)) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hx.pow 2)))
    have hL : Tendsto (fun R : ℝ => q R - b ^ 2 * R⁻¹ ^ 2 - q R * b ^ 2 * R⁻¹ ^ 4) atTop
        (𝓝 (-a ^ 2 + b ^ 2 * a⁻¹ ^ 2)) := by
      simpa using (hq.sub (tendsto_const_nhds.mul (hx.pow 2))).sub
        ((hq.mul tendsto_const_nhds).mul (hx.pow 4))
    have hU : Tendsto (fun R : ℝ => 2 * C * R⁻¹ ^ 2 + C ^ 2 * R⁻¹ ^ 6) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hx.pow 2)).add (tendsto_const_nhds.mul (hx.pow 6))
    have hlim := le_of_tendsto_of_tendsto hL hU hev
    have hdiv : b ^ 2 / a ^ 2 ≤ a ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv] at hlim
      linarith
    have hbsq : b ^ 2 ≤ (a ^ 2) ^ 2 := by
      have h := (div_le_iff₀ (sq_pos_of_pos ha0)).mp hdiv
      simpa only [pow_two] using h
    exact le_of_sq_le_sq hbsq (sq_nonneg a)
  change b ≤ 1
  have hL : Tendsto (fun _ : ℝ => b) (𝓝[>] 1) (𝓝 b) := tendsto_const_nhds
  have hU : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 1) (𝓝 1) := by
    have hc : ContinuousWithinAt (fun a : ℝ => a ^ 2) (Ioi 1) 1 :=
      (continuous_id.pow 2).continuousWithinAt
    simpa using hc.tendsto
  exact le_of_tendsto_of_tendsto hL hU (mem_of_superset self_mem_nhdsWithin hle)

/-- The sharp Koebe theorem on the unit disk. -/
theorem ball_subset_image_quarter {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1)) :
    ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1 :=
  KoebeQuarter.ball_subset_image_of_secondCoeffBound
    (KoebeBieberbach.secondCoeffBound_of_exterior norm_first_exterior_coefficient_le_one) hd hi

/-- The sharp analytic estimates for a normalized exterior chart in Section 20. -/
theorem exterior_estimates {K : Set ℂ} {t : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) :
    (∀ z : ℂ, pt z ∉ unboundedComp K → ‖z‖ ≤ 4 * Real.exp t) ∧
    ∀ z ∈ closure D, z ≠ 0 → ‖value (f (pt z)) - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t :=
  KoebeRadius.estimates_of_secondCoeffBound
    (KoebeBieberbach.secondCoeffBound_of_exterior norm_first_exterior_coefficient_le_one) hf hK

/-- In particular, a generated plane ray satisfies the two exterior estimates at each capacity
time. -/
theorem generated_exterior_estimates {a : PlaneRay} (ha : a.generated) (t : ℝ) :
    (∀ z : ℂ, pt z ∉ a.domain t → ‖z‖ ≤ 4 * Real.exp t) ∧
    ∀ z ∈ closure D, z ≠ 0 → ‖value (a.inv t (pt z)) - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t :=
  exterior_estimates (N74_1Ray.atTip_of_generated ha t).1 (mem_insert _ _)

end IGBlueprint.Lib.KoebeAreaBound
