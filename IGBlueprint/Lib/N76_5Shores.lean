import IGBlueprint.Lib.N76_5Totals
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N21_2FinPull
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Shore lengths of a strip field: adding a continuous function reweights the shore measure by the
exponential of half of `γ` times the function, and a translation of the strip moves it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Convolution

namespace IGBlueprint.N765

/-! ### The circle tests -/

/-- The mollified circle. -/
def circ (y ε δ : ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (fun v => radialMollifier ((w - v) / δ) /
    ((∫ u : ℂ, radialMollifier u) * δ ^ 2)) y ε

theorem radialMollifier_eq (z : ℂ) : radialMollifier z = expNegInvGlue (1 - ‖z‖ ^ 2) := by
  unfold radialMollifier expNegInvGlue
  by_cases h : ‖z‖ < 1
  · have h1 : ¬ 1 - ‖z‖ ^ 2 ≤ 0 := by
      have := norm_nonneg z
      nlinarith
    rw [if_pos h, if_neg h1]
  · have h1 : 1 - ‖z‖ ^ 2 ≤ 0 := by
      have := not_lt.1 h
      nlinarith
    rw [if_neg h, if_pos h1]

theorem contDiff_radialMollifier : ContDiff ℝ (⊤ : ℕ∞) radialMollifier := by
  have e : radialMollifier = fun z => expNegInvGlue (1 - ‖z‖ ^ 2) := funext radialMollifier_eq
  rw [e]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialMollifier_nonneg (z : ℂ) : 0 ≤ radialMollifier z := by
  rw [radialMollifier_eq]; exact expNegInvGlue.nonneg _

theorem radialMollifier_eq_zero {z : ℂ} (h : 1 ≤ ‖z‖) : radialMollifier z = 0 := by
  unfold radialMollifier; rw [if_neg (not_lt.2 h)]

theorem hasCompactSupport_radialMollifier : HasCompactSupport radialMollifier := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact radialMollifier_eq_zero hz.le

theorem integrable_radialMollifier : Integrable radialMollifier :=
  contDiff_radialMollifier.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_radialMollifier

theorem integral_radialMollifier_pos : 0 < ∫ u : ℂ, radialMollifier u := by
  refine integral_pos_of_integrable_nonneg_nonzero contDiff_radialMollifier.continuous
    integrable_radialMollifier radialMollifier_nonneg (x := 0) ?_
  rw [radialMollifier_eq]
  exact (expNegInvGlue.pos_of_pos (by simp)).ne'

/-- The mollifier of width `δ`, of total mass one. -/
def moll (δ : ℝ) (w : ℂ) : ℝ :=
  radialMollifier (w / δ) / ((∫ u : ℂ, radialMollifier u) * δ ^ 2)

theorem contDiff_moll (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (moll δ) := by
  unfold moll
  have h : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => w / (δ : ℂ) := by
    simp only [div_eq_mul_inv]; exact contDiff_id.mul contDiff_const
  exact (contDiff_radialMollifier.comp h).div_const _

theorem moll_eq_zero {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (h : δ ≤ ‖w‖) : moll δ w = 0 := by
  unfold moll
  rw [radialMollifier_eq_zero, zero_div]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, le_div_iff₀ hδ, one_mul]
  exact h

theorem hasCompactSupport_moll {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (moll δ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ) fun w hw => ?_
  rw [mem_closedBall_zero_iff, not_le] at hw
  exact moll_eq_zero hδ hw.le

theorem circ_eq (y ε δ : ℝ) (w : ℂ) :
    circ y ε δ w = (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), moll δ (w - circleMap y ε θ) := by
  unfold circ Real.circleAverage
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  rfl

theorem contDiff_circ {δ : ℝ} (hδ : 0 < δ) (y ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (circ y ε δ) := by
  set μ : Measure ℂ := (volume.restrict (Ioc 0 (2 * π))).map (circleMap (y : ℂ) ε) with hμ
  have hm : Measurable (circleMap (y : ℂ) ε) := (continuous_circleMap _ _).measurable
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have h := (hasCompactSupport_moll hδ).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (μ := μ) (f := fun _ : ℂ => (1 : ℝ))
    (locallyIntegrable_const 1) (contDiff_moll δ)
  have e : circ y ε δ = fun w => (2 * π)⁻¹ *
      ((fun _ : ℂ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] moll δ) w := by
    funext w
    rw [circ_eq, convolution_def, hμ, integral_map hm.aemeasurable]
    · simp
    · exact (aestronglyMeasurable_const.mul
        ((contDiff_moll δ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  rw [e]
  exact contDiff_const.mul h

theorem circ_eq_zero {y ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {w : ℂ} (h : ε + δ < ‖w - y‖) :
    circ y ε δ w = 0 := by
  rw [circ_eq, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro θ _
  refine moll_eq_zero hδ ?_
  have h1 : ‖circleMap (y : ℂ) ε θ - y‖ = ε := by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hε]
  have h2 := norm_sub_le_norm_sub_add_norm_sub w (circleMap (y : ℂ) ε θ) y
  linarith

/-- The test of the inward average, before it is read as a test function. -/
def inFun (y ε : ℝ) (n j : ℕ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((j : ℝ) * w.im - 1) * circ y ε ((n : ℝ) + 1)⁻¹ w

theorem contDiff_inFun (y ε : ℝ) (n j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (inFun y ε n j) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => (j : ℝ) * w.im - 1 :=
    (contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const
  exact (Real.smoothTransition.contDiff.comp h).mul (contDiff_circ (by positivity) y ε)

theorem tsupport_inFun {y ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (n j : ℕ) :
    HasCompactSupport (inFun y ε n j) ∧ tsupport (inFun y ε n j) ⊆ points quantumStrip := by
  set δ : ℝ := ((n : ℝ) + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by have := n.cast_nonneg (α := ℝ); linarith)
  set K : Set ℂ := Metric.closedBall (y : ℂ) (ε + δ) ∩ {w | 1 ≤ (j : ℝ) * w.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
  have hsub : Function.support (inFun y ε n j) ⊆ K := by
    intro w hw
    rw [Function.mem_support, inFun, mul_ne_zero_iff] at hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact not_lt.1 fun h => hw.2 (circ_eq_zero hε hδ0 h)
    · by_contra h
      exact hw.1 (Real.smoothTransition.zero_of_nonpos (by
        have := not_le.1 (show ¬ 1 ≤ (j : ℝ) * w.im from h); linarith))
  have ht : tsupport (inFun y ε n j) ⊆ K := closure_minimal hsub hKc.isClosed
  refine ⟨hKc.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans fun w hw => ?_⟩
  have e : points quantumStrip = stripArea := by
    refine IsOpen.interior_eq ?_
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  rw [e]
  have h1 : 0 < w.im := by
    have h2 : (1 : ℝ) ≤ j * w.im := hw.2
    by_contra h3
    have : (j : ℝ) * w.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos j.cast_nonneg (not_lt.1 h3)
    linarith
  refine ⟨h1, ?_⟩
  have h4 : ‖w - y‖ ≤ ε + δ := by
    have := hw.1; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have h5 := Complex.abs_im_le_norm (w - y)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h5
  have := Real.pi_gt_three
  have := le_abs_self w.im
  linarith

theorem asTest_eq {U : Window} {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ points U) : ⇑(asTest U f) = f := by
  have h : ∃ φ : Test U, ∀ z, φ z = f z := ⟨⟨f, hf, hc, hU⟩, fun _ => rfl⟩
  exact funext (Classical.epsilon_spec h)

theorem circleTest_eq {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) (n : ℕ) :
    ⇑(circleTest (U := ⊤) (y : ℂ) ε n) = circ y ε ((n : ℝ) + 1)⁻¹ := by
  have hδ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  refine asTest_eq (contDiff_circ hδ y ε) ?_ (subset_univ _)
  refine HasCompactSupport.intro (isCompact_closedBall (y : ℂ) (ε + ((n : ℝ) + 1)⁻¹)) fun w hw => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
  exact circ_eq_zero hε hδ hw

theorem inwardTerm_eq (g : Fld quantumStrip) {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (n j : ℕ) :
    inwardTerm g y ε n j = 2 * g (asTest quantumStrip (inFun y ε n j)) := by
  unfold inwardTerm
  rw [if_pos hε]
  congr 3
  funext w
  rw [circleTest_eq hε.1.le]
  rfl

theorem asTest_inFun {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (n j : ℕ) :
    ⇑(asTest quantumStrip (inFun y ε n j)) = inFun y ε n j :=
  asTest_eq (contDiff_inFun _ _ _ _) (tsupport_inFun hε.1.le hε.2 n j).1
    (tsupport_inFun hε.1.le hε.2 n j).2

/-! ### Uniqueness of the shore measure -/

theorem inwardInner_def (g : Fld quantumStrip) (y ε : ℝ) (n : ℕ) :
    inwardInner g y ε n = scalarLimit (inwardTerm g y ε n) := rfl

theorem inwardAverage_def (g : Fld quantumStrip) (y ε : ℝ) :
    inwardAverage g y ε = scalarLimit (inwardInner g y ε) := rfl

attribute [local irreducible] inwardAverage inwardInner inwardTerm

/-- The inward averages converge locally and the length approximations have the vague limit `ν`. -/
def ShoreGood (γ : ℝ) (g : Fld quantumStrip) (ν : Measure ℝ) : Prop :=
  InwardPatch g ∧ vagueLocal univ (stripLengthApprox γ g) ν

theorem approx_eq (γ : ℝ) (g : Fld quantumStrip) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    stripLengthApprox γ g ε = weight volume
      (fun y => ε ^ (γ ^ 2 / 4) * Real.exp (γ * inwardAverage g y ε / 2)) := by
  unfold stripLengthApprox; rw [if_pos hε]

theorem approx_lt_top (γ : ℝ) {g : Fld quantumStrip} (hg : InwardPatch g) {K : Set ℝ}
    (hK : IsCompact K) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), stripLengthApprox γ g ε K < ⊤ := by
  obtain ⟨δ, hδ, hc, -⟩ := hg K hK
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
  have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le hδ.2⟩
  have hca : ContinuousOn (fun y => ε ^ (γ ^ 2 / 4) *
      Real.exp (γ * inwardAverage g y ε / 2)) K := by
    have h1 : ContinuousOn (fun y => inwardAverage g y ε) K :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hε⟩
    exact continuousOn_const.mul (((continuousOn_const.mul h1).div_const 2).rexp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hca
  rw [approx_eq γ g hε1]
  unfold weight
  rw [withDensity_apply _ hK.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C)
    ((ae_restrict_mem hK.measurableSet).mono fun y hy => ?_)) ?_
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y hy))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem tendsto_two_pow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem stripLengthLimit_eq {γ : ℝ} {g : Fld quantumStrip} {ν : Measure ℝ}
    (h : ShoreGood γ g ν) : stripLengthLimit γ g = ν := by
  obtain ⟨hp, h0, hK, hf⟩ := h
  have hd : dyadicVague univ (stripLengthApprox γ g) ν :=
    ⟨h0, hK, fun B _ hB => tendsto_two_pow.eventually (approx_lt_top γ hp hB),
      fun f hfc hfs hsub => (hf f hfc hfs hsub).comp tendsto_two_pow⟩
  have hex : ∃ μ, dyadicVague univ (stripLengthApprox γ g) μ := ⟨ν, hd⟩
  unfold stripLengthLimit dyadicMeasure
  rw [dif_pos hex]
  have h' := hex.choose_spec
  have : IsFiniteMeasureOnCompacts ν := ⟨fun B hB => hd.2.1 B (subset_univ _) hB⟩
  have : IsFiniteMeasureOnCompacts hex.choose := ⟨fun B hB => h'.2.1 B (subset_univ _) hB⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  exact tendsto_nhds_unique (h'.2.2.2 f f.continuous f.hasCompactSupport (subset_univ _))
    (hd.2.2.2 f f.continuous f.hasCompactSupport (subset_univ _))

/-! ### Adding a continuous function -/

/-- The mean of `ψ` over the upper half circle. -/
def halfMean (ψ : ℂ → ℝ) (y ε : ℝ) : ℝ := π⁻¹ * ∫ θ in (0 : ℝ)..π, ψ (circleMap y ε θ)

theorem continuous_halfMean {ψ : ℂ → ℝ} (hψ : Continuous ψ) :
    Continuous fun p : ℝ × ℝ => halfMean ψ p.1 p.2 := by
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
  refine hψ.comp ?_
  unfold circleMap
  fun_prop

theorem halfMean_zero (ψ : ℂ → ℝ) (y : ℝ) : halfMean ψ y 0 = ψ y := by
  have : (fun θ => ψ (circleMap (y : ℂ) 0 θ)) = fun _ => ψ y := by
    funext θ; simp [circleMap]
  unfold halfMean
  rw [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀]
  exact Real.pi_ne_zero

theorem tendsto_above {ψ : ℂ → ℝ} (hψ : Continuous ψ) {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) : Tendsto (fun j => ∫ w, ψ w * inFun y ε n j w) atTop
      (𝓝 (∫ w, {w : ℂ | 0 < w.im}.indicator ψ w * circ y ε ((n : ℝ) + 1)⁻¹ w)) := by
  set δ : ℝ := ((n : ℝ) + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hcs : HasCompactSupport (circ y ε δ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (y : ℂ) (ε + δ)) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
    exact circ_eq_zero hε.1.le hδ0 hw
  have hcc : Continuous (circ y ε δ) := (contDiff_circ hδ0 y ε).continuous
  refine tendsto_integral_of_dominated_convergence (fun w => ‖ψ w * circ y ε δ w‖)
    (fun j => (hψ.mul (contDiff_inFun y ε n j).continuous).aestronglyMeasurable)
    ((hψ.mul hcc).integrable_of_hasCompactSupport hcs.mul_left).norm
    (fun j => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · rw [inFun, ← hδ, norm_mul, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · by_cases h : 0 < w.im
    · rw [indicator_of_mem (show w ∈ {w : ℂ | 0 < w.im} from h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (2 / w.im))] with j hj
      have : 2 ≤ (j : ℝ) * w.im := (div_le_iff₀ h).1 hj
      rw [inFun, ← hδ, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    · rw [indicator_of_notMem (show w ∉ {w : ℂ | 0 < w.im} from h), zero_mul]
      refine tendsto_const_nhds.congr fun j => ?_
      have : (j : ℝ) * w.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos j.cast_nonneg (not_lt.1 h)
      rw [inFun, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]

theorem integral_moll_mul (F : ℂ → ℝ) (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ w, moll δ (w - c) * F w = (∫ u : ℂ, radialMollifier u)⁻¹ *
      ∫ u, radialMollifier u * F (c + δ * u) := by
  set C := ∫ u : ℂ, radialMollifier u with hC
  have h1 : ∫ w, moll δ (w - c) * F w = ∫ w, moll δ w * F (c + w) := by
    rw [← integral_add_left_eq_self (fun w => moll δ (w - c) * F w) c]
    simp only [add_sub_cancel_left]
  have h2 := Measure.integral_comp_smul (volume : Measure ℂ) (fun w => moll δ w * F (c + w)) δ
  rw [Complex.finrank_real_complex, abs_of_nonneg (by positivity), smul_eq_mul] at h2
  have h3 : ∀ u : ℂ, moll δ (δ • u) * F (c + δ • u) =
      (C * δ ^ 2)⁻¹ * (radialMollifier u * F (c + δ * u)) := by
    intro u
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    rw [Complex.real_smul, moll, mul_div_cancel_left₀ u hδc, ← hC]
    ring
  simp_rw [h3] at h2
  rw [integral_const_mul] at h2
  have hδ2 : δ ^ 2 ≠ 0 := by positivity
  rw [h1]
  have h4 := congrArg (fun x => δ ^ 2 * x) h2
  rw [mul_inv_cancel_left₀ hδ2] at h4
  rw [← h4, mul_inv]
  field_simp

theorem tendsto_upper {ψ : ℂ → ℝ} (hψ : Continuous ψ) {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ∫ w, {w : ℂ | 0 < w.im}.indicator ψ w * circ y ε ((n : ℝ) + 1)⁻¹ w)
      atTop (𝓝 (halfMean ψ y ε / 2)) := by
  set F : ℂ → ℝ := {w : ℂ | 0 < w.im}.indicator ψ with hF
  set C := ∫ u : ℂ, radialMollifier u with hC
  have hC0 : 0 < C := integral_radialMollifier_pos
  have hFm : Measurable F :=
    hψ.measurable.indicator (measurableSet_lt measurable_const Complex.measurable_im)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (y : ℂ) 2).exists_bound_of_continuousOn hψ.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (Metric.mem_closedBall_self zero_le_two))
  have hδ0 : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hδ1 : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by have := n.cast_nonneg (α := ℝ); linarith)
  have hcirc : ∀ θ, ‖circleMap (y : ℂ) ε θ - y‖ = ε := fun θ => by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hε.1.le]
  have hbd : ∀ (n : ℕ) (θ : ℝ) (u : ℂ), ‖radialMollifier u *
      F (circleMap y ε θ + ((n : ℝ) + 1)⁻¹ * u)‖ ≤ radialMollifier u * M := by
    intro n θ u
    by_cases hu : 1 ≤ ‖u‖
    · simp [radialMollifier_eq_zero hu]
    rw [norm_mul, Real.norm_of_nonneg (radialMollifier_nonneg u)]
    refine mul_le_mul_of_nonneg_left ?_ (radialMollifier_nonneg u)
    refine (norm_indicator_le_norm_self _ _).trans (hM _ ?_)
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [hcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδ0 n).le]
    have : ((n : ℝ) + 1)⁻¹ * ‖u‖ ≤ 1 * 1 :=
      mul_le_mul (hδ1 n) (not_le.1 hu).le (norm_nonneg _) zero_le_one
    linarith [hε.2]
  set B : ℕ → ℝ → ℝ := fun n θ => C⁻¹ * ∫ u, radialMollifier u *
    F (circleMap y ε θ + ((n : ℝ) + 1)⁻¹ * u) with hB
  have hBc : ∀ (n : ℕ) (θ : ℝ), ∫ w, moll ((n : ℝ) + 1)⁻¹ (w - circleMap y ε θ) * F w = B n θ := by
    intro n θ
    rw [integral_moll_mul F _ (hδ0 n)]
  have hswap : ∀ n : ℕ, ∫ w, F w * circ y ε ((n : ℝ) + 1)⁻¹ w =
      (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), B n θ := by
    intro n
    set δ : ℝ := ((n : ℝ) + 1)⁻¹ with hδ
    have hint : Integrable (Function.uncurry fun (w : ℂ) (θ : ℝ) =>
        moll δ (w - circleMap y ε θ) * F w) (volume.prod (volume.restrict (Ioc 0 (2 * π)))) := by
      obtain ⟨Mm, hMm⟩ := (hasCompactSupport_moll (hδ0 n)).exists_bound_of_continuous
        (contDiff_moll _).continuous
      have hg : Integrable ((Metric.closedBall (y : ℂ) 2).indicator fun _ => Mm * M) :=
        (integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
      refine Integrable.mono' (hg.comp_fst (volume.restrict (Ioc 0 (2 * π)))) ?_
        (Eventually.of_forall fun p => ?_)
      · have h1 : Measurable fun p : ℂ × ℝ => moll δ (p.1 - circleMap y ε p.2) :=
          (contDiff_moll δ).continuous.measurable.comp
            (measurable_fst.sub ((continuous_circleMap _ _).measurable.comp measurable_snd))
        exact (h1.mul (hFm.comp measurable_fst)).aestronglyMeasurable
      · obtain ⟨w, θ⟩ := p
        simp only [Function.uncurry_apply_pair]
        by_cases hw : w ∈ Metric.closedBall (y : ℂ) 2
        · rw [indicator_of_mem hw, norm_mul]
          exact mul_le_mul (hMm _) ((norm_indicator_le_norm_self _ _).trans (hM _ hw))
            (norm_nonneg _) ((norm_nonneg _).trans (hMm 0))
        · have : moll δ (w - circleMap y ε θ) = 0 := by
            refine moll_eq_zero (hδ0 n) ?_
            rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
            have h2 := norm_sub_le_norm_sub_add_norm_sub w (circleMap (y : ℂ) ε θ) y
            rw [hcirc] at h2
            linarith [hε.2, hδ1 n]
          simp [this, indicator_of_notMem hw]
    have e : ∀ w, F w * circ y ε δ w =
        (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), moll δ (w - circleMap y ε θ) * F w := by
      intro w
      rw [circ_eq, integral_mul_const]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_integral_swap hint]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun θ => hBc n θ))
  have hBlim : ∀ θ, Real.sin θ ≠ 0 → Tendsto (fun n => B n θ) atTop (𝓝 (F (circleMap y ε θ))) := by
    intro θ hθ
    set c := circleMap (y : ℂ) ε θ with hc
    have him : c.im ≠ 0 := by
      have : c.im = ε * Real.sin θ := by
        rw [hc]; simp [circleMap, Complex.exp_ofReal_mul_I_im]
      rw [this]; exact mul_ne_zero hε.1.ne' hθ
    have hFat : ContinuousAt F c := by
      rcases lt_or_gt_of_ne him with h | h
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
        exact (indicator_of_notMem (show w ∉ {w : ℂ | 0 < w.im} from not_lt.2 (le_of_lt hw)) ψ).symm
      · refine hψ.continuousAt.congr ?_
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
        exact (indicator_of_mem (show w ∈ {w : ℂ | 0 < w.im} from hw) ψ).symm
    have h1 : Tendsto (fun n : ℕ => ∫ u, radialMollifier u * F (c + ((n : ℝ) + 1)⁻¹ * u))
        atTop (𝓝 (∫ u, radialMollifier u * F c)) := by
      refine tendsto_integral_of_dominated_convergence (fun u => radialMollifier u * M)
        (fun n => ?_) (integrable_radialMollifier.mul_const M)
        (fun n => Eventually.of_forall fun u => hbd n θ u) (Eventually.of_forall fun u => ?_)
      · exact (contDiff_radialMollifier.continuous.measurable.mul
          (hFm.comp (measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable
      · refine tendsto_const_nhds.mul (hFat.tendsto.comp ?_)
        have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).mul_const u
        rw [Complex.ofReal_zero, zero_mul] at h3
        have h4 := h3.const_add c
        rw [add_zero] at h4
        exact h4
    rw [integral_mul_const, ← hC] at h1
    have h5 := h1.const_mul C⁻¹
    rwa [inv_mul_cancel_left₀ hC0.ne'] at h5
  have hsin : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)), Real.sin θ ≠ 0 := by
    have h1 : ∀ᵐ θ : ℝ, θ ∉ ({π, 2 * π} : Set ℝ) :=
      (Set.toFinite _).countable.ae_notMem _
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioc] with θ h2 h3 h4
    rw [mem_insert_iff, mem_singleton_iff, not_or] at h2
    rcases lt_or_gt_of_ne h2.1 with h | h
    · exact (Real.sin_pos_of_pos_of_lt_pi h3.1 h).ne' h4
    · have h5 : θ < 2 * π := lt_of_le_of_ne h3.2 h2.2
      have h6 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h) (by linarith)
      rw [Real.sin_sub_pi] at h6
      linarith
  have hlim : Tendsto (fun n => ∫ θ in Ioc 0 (2 * π), B n θ) atTop
      (𝓝 (∫ θ in Ioc 0 (2 * π), F (circleMap y ε θ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun θ => ?_)
      (hsin.mono fun θ h => hBlim θ h)
    · have h1 : StronglyMeasurable fun p : ℝ × ℂ => radialMollifier p.2 *
          F (circleMap y ε p.1 + ((n : ℝ) + 1)⁻¹ * p.2) := by
        refine Measurable.stronglyMeasurable ?_
        refine (contDiff_radialMollifier.continuous.measurable.comp measurable_snd).mul
          (hFm.comp ?_)
        exact ((continuous_circleMap _ _).measurable.comp measurable_fst).add
          (measurable_const.mul measurable_snd)
      exact (h1.integral_prod_right'.const_mul C⁻¹).aestronglyMeasurable
    · rw [hB]; dsimp only
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hC0.le]
      have h1 := norm_integral_le_of_norm_le (integrable_radialMollifier.mul_const M)
        (Eventually.of_forall fun u => hbd n θ u)
      rw [integral_mul_const, ← hC] at h1
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hC0.le)).trans_eq
        (inv_mul_cancel_left₀ hC0.ne' M)
  have hhalf : ∫ θ in Ioc 0 (2 * π), F (circleMap y ε θ) =
      ∫ θ in (0 : ℝ)..π, ψ (circleMap y ε θ) := by
    have h1 : ∀ θ ∈ Ioc 0 (2 * π), F (circleMap y ε θ) =
        (Ioo 0 π).indicator (fun θ => ψ (circleMap y ε θ)) θ := by
      intro θ hθ
      have him : (circleMap (y : ℂ) ε θ).im = ε * Real.sin θ := by
        simp [circleMap, Complex.exp_ofReal_mul_I_im]
      by_cases h : θ < π
      · rw [indicator_of_mem (show θ ∈ Ioo 0 π from ⟨hθ.1, h⟩)]
        refine indicator_of_mem ?_ ψ
        change 0 < (circleMap (y : ℂ) ε θ).im
        rw [him]; exact mul_pos hε.1 (Real.sin_pos_of_pos_of_lt_pi hθ.1 h)
      · rw [indicator_of_notMem (show θ ∉ Ioo 0 π from fun h' => h h'.2)]
        refine indicator_of_notMem ?_ ψ
        change ¬ 0 < (circleMap (y : ℂ) ε θ).im
        rw [him, not_lt]
        refine mul_nonpos_of_nonneg_of_nonpos hε.1.le ?_
        have h2 : Real.sin (θ - 2 * π) = Real.sin θ := Real.sin_sub_two_pi θ
        rw [← h2]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2])
          (by linarith [not_lt.1 h])
    rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    congr 2
    rw [inter_eq_right.2]
    exact Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by linarith [Real.pi_pos]))
  simp_rw [hswap]
  have h := hlim.const_mul (2 * π)⁻¹
  rw [hhalf] at h
  have e : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..π, ψ (circleMap y ε θ) = halfMean ψ y ε / 2 := by
    unfold halfMean; rw [mul_inv]; ring
  rwa [e] at h

theorem scalarLimit_eq {a : ℕ → ℝ} {v : ℝ} (h : Tendsto a atTop (𝓝 v)) : scalarLimit a = v := by
  have hex : ∃ v, Tendsto a atTop (𝓝 v) := ⟨v, h⟩
  unfold scalarLimit
  rw [dif_pos hex]
  exact tendsto_nhds_unique hex.choose_spec h

theorem inward_add {ψ : ℂ → ℝ} (hψ : Continuous ψ) {g : Fld quantumStrip} {y ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (h : InwardConverges g y ε) :
    InwardConverges (g + regular quantumStrip ψ) y ε ∧
      inwardAverage (g + regular quantumStrip ψ) y ε = inwardAverage g y ε + halfMean ψ y ε := by
  set g' := g + regular quantumStrip ψ with hg'
  set A : ℕ → ℝ := fun n =>
    ∫ w, {w : ℂ | 0 < w.im}.indicator ψ w * circ y ε ((n : ℝ) + 1)⁻¹ w with hA
  have hterm : ∀ n j, inwardTerm g' y ε n j =
      inwardTerm g y ε n j + 2 * ∫ w, ψ w * inFun y ε n j w := by
    intro n j
    rw [inwardTerm_eq g' hε, inwardTerm_eq g hε, hg']
    change 2 * (g _ + regular quantumStrip ψ _) = _
    rw [Lib.N25_2.regular_apply (hψ.locallyIntegrable.locallyIntegrableOn _), asTest_inFun hε,
      mul_add]
  have hin : ∀ᶠ n : ℕ in atTop, Tendsto (inwardTerm g' y ε n) atTop
      (𝓝 (inwardInner g y ε n + 2 * A n)) ∧
      inwardInner g' y ε n = inwardInner g y ε n + 2 * A n := by
    filter_upwards [h.1] with n hn
    have h1 : Tendsto (inwardTerm g' y ε n) atTop (𝓝 (inwardInner g y ε n + 2 * A n)) :=
      (hn.add ((tendsto_above hψ (y := y) hε n).const_mul 2)).congr fun j => (hterm n j).symm
    exact ⟨h1, (inwardInner_def g' y ε n).trans (scalarLimit_eq h1)⟩
  have hout : Tendsto (inwardInner g' y ε) atTop (𝓝 (inwardAverage g y ε + halfMean ψ y ε)) := by
    have h1 := h.2.add ((tendsto_upper hψ (y := y) hε).const_mul 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
    exact h1.congr' (hin.mono fun n hn => hn.2.symm)
  have hav : inwardAverage g' y ε = inwardAverage g y ε + halfMean ψ y ε :=
    (inwardAverage_def g' y ε).trans (scalarLimit_eq hout)
  refine ⟨⟨hin.mono fun n hn => hn.2 ▸ hn.1, ?_⟩, hav⟩
  rw [hav]; exact hout

/-- **Adding a continuous function reweights the shore measure.** -/
theorem shoreGood_add {γ : ℝ} {ψ : ℂ → ℝ} (hψ : Continuous ψ) {g : Fld quantumStrip}
    {ν : Measure ℝ} (h : ShoreGood γ g ν) :
    ShoreGood γ (g + regular quantumStrip ψ)
      (weight ν fun y => Real.exp (γ * ψ y / 2)) := by
  obtain ⟨hp, h0, hK, hf⟩ := h
  set g' := g + regular quantumStrip ψ with hg'
  have hp' : InwardPatch g' := by
    intro K hKc
    obtain ⟨δ, hδ, hc, hcv⟩ := hp K hKc
    have hε1 : ∀ ε ∈ Ioo 0 δ, ε ∈ Ioo (0 : ℝ) 1 := fun ε hε => ⟨hε.1, hε.2.trans_le hδ.2⟩
    refine ⟨δ, hδ, ?_, fun y hy ε hε => (inward_add hψ (hε1 ε hε) (hcv y hy ε hε)).1⟩
    refine (hc.add (continuous_halfMean hψ).continuousOn).congr fun p hp => ?_
    exact (inward_add hψ (hε1 p.2 hp.2) (hcv p.1 hp.1 p.2 hp.2)).2
  set e0 : ℝ → ℝ := fun y => Real.exp (γ * ψ y / 2) with he0
  have he0c : Continuous e0 :=
    ((continuous_const.mul (hψ.comp Complex.continuous_ofReal)).div_const 2).rexp
  have hw : ∀ (μ : Measure ℝ) (d : ℝ → ℝ), AEMeasurable d μ → (∀ y, 0 ≤ d y) → ∀ f : ℝ → ℝ,
      ∫ y, f y ∂weight μ d = ∫ y, d y * f y ∂μ := by
    intro μ d hd hd0 f
    unfold weight
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp [ENNReal.toReal_ofReal (hd0 y)])
  refine ⟨hp', ?_, fun B _ hB => ?_, fun f hfc hfs _ => ?_⟩
  · simp
  · obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn he0c.continuousOn
    unfold weight
    rw [withDensity_apply _ hB.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C)
      ((ae_restrict_mem hB.measurableSet).mono fun y hy => ?_)) ?_
    · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y hy))
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK B (subset_univ _) hB)
  set K := tsupport f with hKdef
  have hKc : IsCompact K := hfs
  obtain ⟨δ, hδ, hc, hcv⟩ := hp K hKc
  have hf0 : ∀ y ∉ K, f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ.1
  set e : ℝ → ℝ → ℝ := fun ε y => Real.exp (γ * halfMean ψ y ε / 2) with he
  have hec : ∀ ε, Continuous (e ε) := fun ε =>
    ((continuous_const.mul ((continuous_halfMean hψ).comp
      (continuous_id.prodMk continuous_const))).div_const 2).rexp
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ y, f y ∂stripLengthApprox γ g' ε =
      ∫ y, e ε y * f y ∂stripLengthApprox γ g ε := by
    filter_upwards [hsmall] with ε hε
    have hε1 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le hδ.2⟩
    set d : ℝ → ℝ := fun y => ε ^ (γ ^ 2 / 4) * Real.exp (γ * inwardAverage g y ε / 2) with hd
    set d' : ℝ → ℝ := fun y => ε ^ (γ ^ 2 / 4) * Real.exp (γ * inwardAverage g' y ε / 2) with hd'
    have hdd : ∀ y ∈ K, d' y = d y * e ε y := by
      intro y hy
      rw [hd', hd, he]; dsimp only
      rw [(inward_add hψ hε1 (hcv y hy ε hε)).2, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hdm : AEMeasurable d (volume.restrict K) := by
      have h1 : ContinuousOn (fun y => inwardAverage g y ε) K :=
        hc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, hε⟩
      exact (continuousOn_const.mul (((continuousOn_const.mul h1).div_const 2).rexp)).aemeasurable
        hKc.measurableSet
    have hd0 : ∀ y, 0 ≤ d y := fun y => mul_nonneg (Real.rpow_nonneg hε.1.le _) (Real.exp_pos _).le
    have hmeas : weight (volume.restrict K) d' =
        weight (weight (volume.restrict K) d) (e ε) := by
      unfold weight
      rw [← withDensity_mul₀ hdm.ennreal_ofReal (hec ε).measurable.ennreal_ofReal.aemeasurable]
      refine withDensity_congr_ae ((ae_restrict_mem hKc.measurableSet).mono fun y hy => ?_)
      change ENNReal.ofReal (d' y) = ENNReal.ofReal (d y) * ENNReal.ofReal (e ε y)
      rw [hdd y hy, ENNReal.ofReal_mul (hd0 y)]
    have hres : ∀ d : ℝ → ℝ, (weight volume d).restrict K = weight (volume.restrict K) d :=
      fun d => restrict_withDensity hKc.measurableSet _
    have hr : ∀ (μ : Measure ℝ) (F : ℝ → ℝ), (∀ y ∉ K, F y = 0) →
        ∫ y, F y ∂μ = ∫ y, F y ∂μ.restrict K := fun μ F hF =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
    rw [approx_eq γ g' hε1, approx_eq γ g hε1, ← hd, ← hd',
      hr (weight volume d') f hf0,
      hr (weight volume d) (fun y => e ε y * f y) (fun y hy => by rw [hf0 y hy, mul_zero]),
      hres, hres, hmeas]
    refine hw _ (e ε) (hec ε).aemeasurable (fun y => (Real.exp_pos _).le) f
  have hlim0 := hf (fun y => e0 y * f y) (he0c.mul hfc) hfs.mul_left (subset_univ _)
  rw [hw ν e0 he0c.aemeasurable (fun y => (Real.exp_pos _).le) f]
  refine Tendsto.congr' (key.mono fun ε h => h.symm) ?_
  have habs := hf (fun y => |f y|) hfc.abs (hfs.comp_left abs_zero) (subset_univ _)
  have hdiff : Tendsto (fun ε => (∫ y, e ε y * f y ∂stripLengthApprox γ g ε) -
      ∫ y, e0 y * f y ∂stripLengthApprox γ g ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    set I := ∫ y, |f y| ∂ν with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    rw [Metric.tendsto_nhds]
    intro η hη
    set η' := η / (I + 2) with hη'
    have hη'0 : 0 < η' := div_pos hη (by linarith)
    have huni : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ K, |e ε y - e0 y| < η' := by
      refine hKc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hG : Continuous fun p : ℝ × ℝ => |e p.1 p.2 - e0 p.2| := by
        refine ((?_ : Continuous fun p : ℝ × ℝ => e p.1 p.2).sub (he0c.comp continuous_snd)).abs
        exact ((continuous_const.mul ((continuous_halfMean hψ).comp
          (continuous_snd.prodMk continuous_fst))).div_const 2).rexp
      refine hG.continuousAt.eventually_lt_const ?_
      simp only [he, he0, halfMean_zero, sub_self, abs_zero]
      exact hη'0
    filter_upwards [hsmall, huni.filter_mono nhdsWithin_le_nhds,
      habs.eventually (gt_mem_nhds (lt_add_one I)), approx_lt_top γ hp hKc] with ε hε hu hI1 hfin
    set μ := stripLengthApprox γ g ε with hμ
    have : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hint : ∀ F : ℝ → ℝ, Continuous F → (∀ y ∉ K, F y = 0) → Integrable F μ := by
      intro F hF hF0
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hF.continuousOn
      have h1 : IntegrableOn F K μ := Integrable.of_bound hF.aestronglyMeasurable C
        ((ae_restrict_mem hKc.measurableSet).mono hC)
      exact h1.integrable_of_forall_notMem_eq_zero hF0
    have h1 := hint (fun y => e ε y * f y) ((hec ε).mul hfc) fun y hy => by rw [hf0 y hy, mul_zero]
    have h2 := hint (fun y => e0 y * f y) (he0c.mul hfc) fun y hy => by rw [hf0 y hy, mul_zero]
    have h3 := hint (fun y => |f y|) hfc.abs fun y hy => by rw [hf0 y hy, abs_zero]
    rw [dist_zero_right, ← integral_sub h1 h2]
    have h4 : ‖∫ y, (e ε y * f y - e0 y * f y) ∂μ‖ ≤ ∫ y, η' * |f y| ∂μ := by
      refine norm_integral_le_of_norm_le (h3.const_mul η') (Eventually.of_forall fun y => ?_)
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ K
      · exact mul_le_mul_of_nonneg_right (hu y hy).le (abs_nonneg _)
      · simp [hf0 y hy]
    rw [integral_const_mul] at h4
    refine h4.trans_lt ?_
    have h5 : η' * (I + 2) = η := div_mul_cancel₀ η (by linarith : I + 2 ≠ 0)
    calc η' * ∫ y, |f y| ∂μ ≤ η' * (I + 1) := mul_le_mul_of_nonneg_left hI1.le hη'0.le
      _ < η' * (I + 2) := mul_lt_mul_of_pos_left (by linarith) hη'0
      _ = η := h5
  have := hdiff.add hlim0
  rw [zero_add] at this
  exact this.congr fun ε => sub_add_cancel _ _

/-! ### Reflection and translation of the strip -/

theorem pull_isometry {f fi : ℂ → ℂ} (hf : Differentiable ℂ f) (h1 : ∀ z, fi (f z) = z)
    (h2 : ∀ z, f (fi z) = z) (hm : MapsTo f (points quantumStrip) (points quantumStrip))
    (hm' : MapsTo fi (points quantumStrip) (points quantumStrip)) (hd : ∀ z, ‖deriv fi z‖ = 1) :
    ∃ P : Test quantumStrip → Test quantumStrip, (∀ φ y, P φ y = φ (fi y)) ∧
      ∀ (h : Fld quantumStrip) (φ : Test quantumStrip),
        pullAdd quantumStrip f (fun _ => 0) h φ = h (P φ) := by
  have hinj : InjOn f (points quantumStrip) := (Function.LeftInverse.injective h1).injOn
  obtain ⟨P, hval, -, hform⟩ := Lib.N21_2Fin.pullAdd_formula_with_testValues
    (U := quantumStrip) (V := quantumStrip) hf.differentiableOn hinj hm
  have himg : f '' points quantumStrip = points quantumStrip :=
    Subset.antisymm hm.image_subset fun y hy => ⟨fi y, hm' hy, h2 y⟩
  have hopen : IsOpen (points quantumStrip) := quantumStrip.isOpen
  have hinv : ∀ z ∈ points quantumStrip, Function.invFunOn f (points quantumStrip) z = fi z := by
    intro z hz
    have h3 := Function.invFunOn_eq (s := points quantumStrip) (f := f) (b := z)
      ⟨fi z, hm' hz, h2 z⟩
    have h4 := congrArg fi h3
    rwa [h1] at h4
  refine ⟨P, fun φ y => ?_, fun h φ => ?_⟩
  · rw [hval, himg]
    by_cases hy : y ∈ points quantumStrip
    · rw [indicator_of_mem hy, hinv y hy]
      have e : Function.invFunOn f (points quantumStrip) =ᶠ[𝓝 y] fi :=
        Filter.eventually_of_mem (hopen.mem_nhds hy) hinv
      rw [e.deriv_eq, hd, one_pow, one_mul]
    · rw [indicator_of_notMem hy]
      refine (image_eq_zero_of_notMem_tsupport fun h' => hy ?_).symm
      have := hm (φ.tsupport_subset h')
      rwa [h2] at this
  · rw [hform (fun _ => 0) continuousOn_const h φ]
    simp

theorem mapsTo_reflect :
    MapsTo (fun z : ℂ => π * Complex.I - z) (points quantumStrip) (points quantumStrip) := by
  have e : points quantumStrip = stripArea := by
    refine IsOpen.interior_eq ?_
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  rw [e]
  intro z hz
  have h1 : (π * Complex.I - z).im = π - z.im := by simp
  refine ⟨?_, ?_⟩
  · rw [h1]; linarith [hz.2]
  · rw [h1]; linarith [hz.1]

theorem mapsTo_shift (m : ℝ) :
    MapsTo (fun z : ℂ => z + m) (points quantumStrip) (points quantumStrip) := by
  have e : points quantumStrip = stripArea := by
    refine IsOpen.interior_eq ?_
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  rw [e]
  intro z hz
  have h1 : (z + m).im = z.im := by simp
  exact ⟨by rw [h1]; exact hz.1, by rw [h1]; exact hz.2⟩

theorem pull_reflect :
    ∃ P : Test quantumStrip → Test quantumStrip, (∀ φ y, P φ y = φ (π * Complex.I - y)) ∧
      ∀ (h : Fld quantumStrip) (φ : Test quantumStrip),
        stripShore h .left φ = h (P φ) := by
  obtain ⟨P, h1, h2⟩ := pull_isometry (f := fun z => π * Complex.I - z)
    (fi := fun z => π * Complex.I - z) (by fun_prop) (fun z => sub_sub_cancel _ _)
    (fun z => sub_sub_cancel _ _) mapsTo_reflect mapsTo_reflect (fun z => by
      rw [deriv_const_sub, deriv_id'', norm_neg, norm_one])
  exact ⟨P, h1, h2⟩

theorem pull_shift (m : ℝ) :
    ∃ P : Test quantumStrip → Test quantumStrip, (∀ φ y, P φ y = φ (y - m)) ∧
      ∀ (h : Fld quantumStrip) (φ : Test quantumStrip),
        pullAdd quantumStrip (fun z => z + (m : ℂ)) (fun _ => 0) h φ = h (P φ) := by
  have hb : MapsTo (fun z : ℂ => z - m) (points quantumStrip) (points quantumStrip) := by
    have := mapsTo_shift (-m)
    simpa only [Complex.ofReal_neg, ← sub_eq_add_neg] using this
  exact pull_isometry (f := fun z => z + (m : ℂ)) (fi := fun z => z - m) (by fun_prop)
    (fun z => add_sub_cancel_right _ _) (fun z => sub_add_cancel _ _) (mapsTo_shift m) hb
    (fun z => by rw [deriv_sub_const, deriv_id'', norm_one])

/-- The function added on a shore when `ψ` is added to the field. -/
def shorePsi (ψ : ℂ → ℝ) (s : Side) (z : ℂ) : ℝ :=
  if s = .left then ψ (π * Complex.I - z) else ψ z

theorem continuous_shorePsi {ψ : ℂ → ℝ} (hψ : Continuous ψ) (s : Side) :
    Continuous (shorePsi ψ s) := by
  unfold shorePsi
  split_ifs
  · exact hψ.comp (continuous_const.sub continuous_id)
  · exact hψ

theorem stripShore_add {ψ : ℂ → ℝ} (hψ : Continuous ψ) (g : Fld quantumStrip) (s : Side) :
    stripShore (g + regular quantumStrip ψ) s =
      stripShore g s + regular quantumStrip (shorePsi ψ s) := by
  cases s
  · obtain ⟨P, hP, h⟩ := pull_reflect
    have hψ' : Continuous (shorePsi ψ .left) := continuous_shorePsi hψ .left
    refine DFunLike.ext _ _ fun φ => ?_
    change _ = stripShore g .left φ + regular quantumStrip (shorePsi ψ .left) φ
    rw [h, h]
    change g (P φ) + regular quantumStrip ψ (P φ) = _
    congr 1
    rw [Lib.N25_2.regular_apply (hψ.locallyIntegrable.locallyIntegrableOn _),
      Lib.N25_2.regular_apply (hψ'.locallyIntegrable.locallyIntegrableOn _)]
    simp_rw [hP]
    rw [← integral_sub_left_eq_self (fun z => ψ z * φ (π * Complex.I - z)) volume (π * Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [shorePsi, if_true, sub_sub_cancel]
  · have h1 : ∀ k : Fld quantumStrip, stripShore k .right = k := fun k => by
      unfold stripShore; rw [if_neg (by decide)]
    have h2 : shorePsi ψ .right = ψ := by
      funext z; unfold shorePsi; rw [if_neg (by decide)]
    rw [h1, h1, h2]

/-- A translated field has translated inward averages. -/
def Translated (g g' : Fld quantumStrip) (t : ℝ) : Prop :=
  ∀ φ φ' : Test quantumStrip, (∀ w, φ' w = φ (w - t)) → g' φ = g φ'

theorem inFun_shift (y t ε : ℝ) (n j : ℕ) (w : ℂ) :
    inFun (y + t) ε n j w = inFun y ε n j (w - t) := by
  unfold inFun
  rw [circ_eq, circ_eq]
  have h1 : (w - (t : ℂ)).im = w.im := by simp
  have h2 : ∀ θ, w - circleMap ((y + t : ℝ) : ℂ) ε θ = w - t - circleMap (y : ℂ) ε θ := by
    intro θ
    unfold circleMap
    push_cast
    ring
  simp_rw [h1, h2]

theorem inwardTerm_translated {g g' : Fld quantumStrip} {t : ℝ} (h : Translated g g' t)
    (y ε : ℝ) : inwardTerm g' y ε = inwardTerm g (y + t) ε := by
  funext n j
  by_cases hε : ε ∈ Ioo (0 : ℝ) 1
  · rw [inwardTerm_eq g' hε, inwardTerm_eq g hε]
    congr 1
    refine h _ _ fun w => ?_
    rw [asTest_inFun hε, asTest_inFun hε, inFun_shift]
  · unfold inwardTerm; rw [if_neg hε, if_neg hε]

theorem shoreGood_translated {γ : ℝ} {g g' : Fld quantumStrip} {t : ℝ} (h : Translated g g' t)
    {ν : Measure ℝ} (hg : ShoreGood γ g ν) : ShoreGood γ g' (ν.map fun y => y - t) := by
  obtain ⟨hp, h0, hK, hf⟩ := hg
  have hin : ∀ y ε, inwardInner g' y ε = inwardInner g (y + t) ε := by
    intro y ε
    funext n
    rw [inwardInner_def, inwardInner_def, inwardTerm_translated h]
  have hav : ∀ y ε, inwardAverage g' y ε = inwardAverage g (y + t) ε := by
    intro y ε
    rw [inwardAverage_def, inwardAverage_def, show inwardInner g' y ε = inwardInner g (y + t) ε
      from hin y ε]
  have hcv : ∀ y ε, InwardConverges g (y + t) ε → InwardConverges g' y ε := by
    intro y ε hc
    unfold InwardConverges
    rw [inwardTerm_translated h, hin, hav]
    exact hc
  have hT : MeasurableEmbedding fun y : ℝ => y - t :=
    (Homeomorph.subRight t).measurableEmbedding
  have happ : ∀ ε, stripLengthApprox γ g' ε = (stripLengthApprox γ g ε).map fun y => y - t := by
    intro ε
    by_cases hε : ε ∈ Ioo (0 : ℝ) 1
    · rw [approx_eq γ g' hε, approx_eq γ g hε]
      simp_rw [hav]
      set d : ℝ → ℝ := fun y => ε ^ (γ ^ 2 / 4) * Real.exp (γ * inwardAverage g y ε / 2) with hd
      change weight volume (fun y => d (y + t)) = (weight volume d).map fun y => y - t
      refine Measure.ext fun s hs => ?_
      unfold weight
      rw [Measure.map_apply hT.measurable hs, withDensity_apply _ hs,
        withDensity_apply _ (hT.measurable hs), ← lintegral_indicator hs,
        ← lintegral_indicator (hT.measurable hs),
        ← lintegral_add_right_eq_self
          (((fun y => y - t) ⁻¹' s).indicator fun y => ENNReal.ofReal (d y)) t]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ s
      · rw [indicator_of_mem hy, indicator_of_mem (show y + t ∈ (fun y => y - t) ⁻¹' s by
          rwa [mem_preimage, add_sub_cancel_right])]
      · rw [indicator_of_notMem hy, indicator_of_notMem (show y + t ∉ (fun y => y - t) ⁻¹' s by
          rwa [mem_preimage, add_sub_cancel_right])]
    · unfold stripLengthApprox
      rw [if_neg hε, if_neg hε, Measure.map_zero]
  refine ⟨fun K hKc => ?_, by simp, fun B _ hB => ?_, fun f hfc hfs _ => ?_⟩
  · obtain ⟨δ, hδ, hc, hcv'⟩ := hp ((fun y => y + t) '' K) (hKc.image (continuous_add_const t))
    refine ⟨δ, hδ, ?_, fun y hy ε hε => hcv y ε (hcv' _ ⟨y, hy, rfl⟩ ε hε)⟩
    have h1 : ContinuousOn (fun p : ℝ × ℝ => inwardAverage g (p.1 + t) p.2) (K ×ˢ Ioo 0 δ) :=
      hc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨p.1, hp.1, rfl⟩, hp.2⟩
    exact h1.congr fun p _ => hav p.1 p.2
  · rw [hT.map_apply]
    have e : (fun y : ℝ => y - t) ⁻¹' B = (fun y => y + t) '' B := by
      ext y
      exact ⟨fun hy => ⟨y - t, hy, sub_add_cancel _ _⟩, fun ⟨x, hx, e⟩ => by
        rw [mem_preimage, ← e, add_sub_cancel_right]; exact hx⟩
    rw [e]
    exact hK _ (subset_univ _) (hB.image (continuous_add_const t))
  · simp_rw [happ, hT.integral_map]
    exact hf (fun y => f (y - t)) (hfc.comp (continuous_sub_right t))
      (hfs.comp_homeomorph (Homeomorph.subRight t)) (subset_univ _)

/-! ### Shore lengths -/

theorem shoreGood_of_readings {γ : ℝ} {k : Fld quantumStrip} (h : StripReadings γ k) (s : Side) :
    ShoreGood γ (stripShore k s) (stripLengthLimit γ (stripShore k s)) :=
  ⟨(h.2.2.2.2 s).1, (h.2.2.2.2 s).2.1⟩

/-- Adding a continuous function reweights each shore. -/
theorem shoreGood_shore_add {γ : ℝ} {ψ : ℂ → ℝ} (hψ : Continuous ψ) {g : Fld quantumStrip}
    {s : Side} {ν : Measure ℝ} (h : ShoreGood γ (stripShore g s) ν) :
    ShoreGood γ (stripShore (g + regular quantumStrip ψ) s)
      (weight ν fun y => Real.exp (γ * shorePsi ψ s y / 2)) := by
  rw [stripShore_add hψ]
  exact shoreGood_add (continuous_shorePsi hψ s) h

theorem beadLen_of_shoreGood {γ : ℝ} {s : Side} {k : Fld quantumStrip} {ν : Measure ℝ}
    (h : ShoreGood γ (stripShore k s) ν) : beadLen γ s k = ν univ := by
  unfold beadLen; rw [stripLengthLimit_eq h]

/-- **Centring keeps the shore lengths.** -/
theorem beadLen_center {γ : ℝ} {k : Fld quantumStrip} (h : StripReadings γ k) (s : Side) :
    beadLen γ s (centerDiskAtMedian γ k) = beadLen γ s k := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, centerDiskAtMedian γ k =
      pullAdd quantumStrip (fun z => z + (m : ℂ)) (fun _ => 0) k := ⟨_, rfl⟩
  obtain ⟨P, hP, hPk⟩ := pull_shift m
  obtain ⟨Q, hQ, hQk⟩ := pull_reflect
  have hr : ∀ k : Fld quantumStrip, stripShore k .right = k := fun k => by
    unfold stripShore; rw [if_neg (by decide)]
  have key : ∃ t : ℝ, Translated (stripShore k s) (stripShore (centerDiskAtMedian γ k) s) t := by
    cases s
    · refine ⟨-m, fun φ φ' h' => ?_⟩
      rw [hm, hQk, hPk, hQk]
      refine congrArg k (DFunLike.ext _ _ fun w => ?_)
      rw [hP, hQ, hQ, h']
      congr 1
      push_cast; ring
    · refine ⟨m, fun φ φ' h' => ?_⟩
      rw [hr, hr, hm, hPk]
      refine congrArg k (DFunLike.ext _ _ fun w => ?_)
      rw [hP, h']
  obtain ⟨t, ht⟩ := key
  have h1 := shoreGood_translated ht (shoreGood_of_readings h s)
  rw [beadLen_of_shoreGood h1, Measure.map_apply (measurable_sub_const t) .univ, preimage_univ]
  rfl

end IGBlueprint.N765
