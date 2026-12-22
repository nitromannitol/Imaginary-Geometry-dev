import IGBlueprint.Lib.N4_1FieldDecomp
import InteractingSLE.Spec.Sec5.Aux61UnionKConf
import InteractingSLE.Spec.Supplement.GW3LawJointIndep
import InteractingSLE.GFF.LocalSets.MarkovNesting
import LQGMetric.Field.MarkovVer2Poinc
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-! # Node 4.1, fact 7: the zero-boundary covariance

* `cov_union`: the covariance of a disjoint union is the sum.
* `cov_push`: conformal invariance on a smaller open set, for tests which cross its boundary.
* `poincare`, `cov_le_sq`: `σ²_V(φ) ≤ C ∫_V φ²` for tests supported in a fixed ball.
* **`tendsto_cov_zero`**, `tendsto_cov`: convergence of the variance for dominated tests which
  converge pointwise on `V` only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace Function
open LQGMetric InteractingSLE.GFF QuantumZipper
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec)
open InteractingSLE.LocalSets (energyC zeroGFFTestCov_eq_inner_covVec covVec_sub
  ofReal_zeroGFFTestCov_eq_iSup zeroGFFTestCov_self_nonneg)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N4_1Field

/-! ### Disjoint unions -/

theorem admissible_add {μ ν : Measure ℂ} (hμ : QuantumZipper.IsAdmissibleH μ)
    (hν : QuantumZipper.IsAdmissibleH ν) : QuantumZipper.IsAdmissibleH (μ + ν) := by
  obtain ⟨h1, ⟨K, hK, hKH, hK0⟩, C, hC, hCb⟩ := hμ
  obtain ⟨h2, ⟨L, hL, hLH, hL0⟩, D, hD, hDb⟩ := hν
  refine ⟨inferInstance, ⟨K ∪ L, hK.union hL, union_subset hKH hLH, ?_⟩, C + D,
    ENNReal.add_lt_top.2 ⟨hC, hD⟩, fun y => ?_⟩
  · rw [Measure.add_apply, compl_union, measure_mono_null inter_subset_left hK0,
      measure_mono_null inter_subset_right hL0, add_zero]
  · rw [lintegral_add_measure]
    exact add_le_add (hCb y) (hDb y)

theorem cov_union {V₁ V₂ : Set ℂ} (h₁ : IsOpen V₁) (h₂ : IsOpen V₂) (hd : Disjoint V₁ V₂)
    (hH : V₁ ∪ V₂ ⊆ QuantumZipper.H) (φ : TestOn upperHalfPlaneOpens) :
    zeroGFFTestCov (V₁ ∪ V₂) φ φ = zeroGFFTestCov V₁ φ φ + zeroGFFTestCov V₂ φ φ := by
  have hsH := φ.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3
  have hp := QuantumZipper.K3.isAdmissibleH_testMeasPos_of φ.continuous φ.hasCompactSupport hsH
  have hn := QuantumZipper.K3.isAdmissibleH_testMeasNeg_of φ.continuous φ.hasCompactSupport hsH
  have hfin : ∀ {V : Set ℂ}, IsOpen V → V ⊆ QuantumZipper.H → ∀ {μ : Measure ℂ},
      QuantumZipper.IsAdmissibleH μ → dualNormSq V (zeroSpace V) μ ≠ ⊤ := fun hV hVH μ hμ =>
    ((QuantumZipper.K3.dualNormSq_zeroSpace_mono hV hVH).trans_lt
      (QuantumZipper.K3.isAdmissibleDual_H_of_isAdmissibleH hμ).2.2).ne
  have hH₁ := subset_union_left.trans hH
  have hH₂ := subset_union_right.trans hH
  have key : ∀ {μ : Measure ℂ}, QuantumZipper.IsAdmissibleH μ →
      (dualNormSq (V₁ ∪ V₂) (zeroSpace (V₁ ∪ V₂)) μ).toReal =
        (dualNormSq V₁ (zeroSpace V₁) μ).toReal + (dualNormSq V₂ (zeroSpace V₂) μ).toReal :=
    fun hμ => by
      rw [QuantumZipper.K3.dualNormSq_union_of_disjoint h₁ h₂ hd,
        ENNReal.toReal_add (hfin h₁ hH₁ hμ) (hfin h₂ hH₂ hμ)]
  unfold zeroGFFTestCov dualCov
  rw [key hp, key hn, key (admissible_add hp hp),
    key (admissible_add hp hn), key (admissible_add hn hp), key (admissible_add hn hn)]
  ring

/-! ### Conformal invariance -/

/-- The conformal push of a test on `m`, as a test on the half-plane. -/
def pushH {f : ℂ → ℂ} (m : Opens ℂ) (hd : DifferentiableOn ℂ f m) (hi : InjOn f m) :
    TestOn m →L[ℝ] TestOn upperHalfPlaneOpens :=
  (testIncl (imageOpens m hd hi) upperHalfPlaneOpens).comp (confPushTest (conf_image m hd hi))

theorem coe_pushH {f : ℂ → ℂ} {m : Opens ℂ} (hd : DifferentiableOn ℂ f m) (hi : InjOn f m)
    (hH : MapsTo f m QuantumZipper.H) (φ : TestOn m) :
    ⇑(pushH m hd hi φ) = ⇑(confPushTest (conf_image m hd hi) φ) :=
  coe_testIncl (U := imageOpens m hd hi) (D := upperHalfPlaneOpens) (image_subset_iff.2 hH) _

theorem cov_push {f : ℂ → ℂ} {m R : Opens ℂ} (hd : DifferentiableOn ℂ f m) (hi : InjOn f m)
    (hRm : R ≤ m) (φ : TestOn m) :
    zeroGFFTestCov (f '' R) (confPushTest (conf_image m hd hi) φ)
      (confPushTest (conf_image m hd hi) φ) = zeroGFFTestCov R φ φ := by
  set Φ := confPushTest (conf_image m hd hi) φ with hΦ
  have hc := conf_image R (hd.mono hRm) (hi.mono hRm)
  have hae (μ : Measure ℂ) : AEMeasurable f (μ.restrict R) :=
    ContinuousOn.aemeasurable (hd.continuousOn.mono hRm) R.isOpen.measurableSet
  have hz : ∀ g ∈ zeroSpace (f '' R), ∀ x ∈ (m : Set ℂ), x ∉ (R : Set ℂ) → g (f x) = 0 := by
    intro g hg x hxm hxR
    by_contra hne
    obtain ⟨u, huR, hu⟩ := hg.2.2 (subset_tsupport g hne)
    exact hxR (hi (hRm huR) hxm hu ▸ huR)
  have h0 : ∀ x ∉ (m : Set ℂ), φ x = 0 := fun x hx => φ.zero_on_compl hx
  have p : ∀ g ∈ zeroSpace (f '' R), ∫ y, g y ∂(testMeasPos Φ) =
      ∫ y, g y ∂(((testMeasPos φ).restrict R).map f) := by
    intro g hg
    rw [QuantumZipper.K3.integral_testMeasPos_K3 Φ.continuous.measurable,
      SupercriticalConformalCovariance.ZBConformal.integral_max_confPushTest (conf_image m hd hi) φ g,
      integral_map (hae _) hg.1.continuous.aestronglyMeasurable,
      ← integral_indicator R.isOpen.measurableSet,
      QuantumZipper.K3.integral_testMeasPos_K3 φ.continuous.measurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    by_cases hxR : x ∈ (R : Set ℂ)
    · rw [indicator_of_mem hxR]
    · rw [indicator_of_notMem hxR, mul_zero]
      by_cases hxm : x ∈ (m : Set ℂ)
      · rw [hz g hg x hxm hxR, mul_zero]
      · simp [h0 x hxm]
  have n : ∀ g ∈ zeroSpace (f '' R), ∫ y, g y ∂(testMeasNeg Φ) =
      ∫ y, g y ∂(((testMeasNeg φ).restrict R).map f) := by
    intro g hg
    rw [QuantumZipper.K3.integral_testMeasNeg_K3 Φ.continuous.measurable,
      SupercriticalConformalCovariance.ZBConformal.integral_max_neg_confPushTest
        (conf_image m hd hi) φ g,
      integral_map (hae _) hg.1.continuous.aestronglyMeasurable,
      ← integral_indicator R.isOpen.measurableSet,
      QuantumZipper.K3.integral_testMeasNeg_K3 φ.continuous.measurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    by_cases hxR : x ∈ (R : Set ℂ)
    · rw [indicator_of_mem hxR]
    · rw [indicator_of_notMem hxR, mul_zero]
      by_cases hxm : x ∈ (m : Set ℂ)
      · rw [hz g hg x hxm hxR, mul_zero]
      · simp [h0 x hxm]
  have := (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  have := (QuantumZipper.K3.isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
  have := (QuantumZipper.K3.isGoodMeas_withDensity Φ.continuous Φ.hasCompactSupport).1
  have := (QuantumZipper.K3.isGoodMeas_withDensity Φ.continuous.neg Φ.hasCompactSupport.neg).1
  have : IsFiniteMeasure (testMeasPos φ) := ‹_›
  have : IsFiniteMeasure (testMeasNeg φ) := ‹_›
  have : IsFiniteMeasure (testMeasPos Φ) := ‹_›
  have : IsFiniteMeasure (testMeasNeg Φ) := ‹_›
  change zeroGFFTestCov (imageOpens R (hd.mono hRm) (hi.mono hRm)) Φ Φ = _
  unfold zeroGFFTestCov
  rw [InteractingSLE.Sec5.Aux61UnionK.dualCov_transport_zs hc p p,
    InteractingSLE.Sec5.Aux61UnionK.dualCov_transport_zs hc p n,
    InteractingSLE.Sec5.Aux61UnionK.dualCov_transport_zs hc n p,
    InteractingSLE.Sec5.Aux61UnionK.dualCov_transport_zs hc n n]

/-! ### The Poincaré bound -/

theorem poincare0 (A : ℝ) (hA1 : 1 ≤ A) {v : ℂ → ℝ} (hv : v ∈ zeroSpace QuantumZipper.H) :
    ∫⁻ z in Metric.ball (0 : ℂ) A, ENNReal.ofReal (v (z + (-2 * Complex.I)) ^ 2) ≤
      ENNReal.ofReal (A ^ 2) * ENNReal.ofReal A * ENNReal.ofReal (2 * Real.pi * energyC v) := by
  have hwc : ContDiff ℝ 1 fun z => v (z + (-2 * Complex.I)) :=
    (hv.1.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have h0 : ∀ z ∈ Metric.sphere (0 : ℂ) 1, v (z + (-2 * Complex.I)) = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport (f := v) fun h => ?_
    have h1 : 0 < (z + (-2 * Complex.I)).im := hv.2.2 h
    have h2 := Complex.abs_im_le_norm z
    rw [mem_sphere_zero_iff_norm.1 hz] at h2
    simp at h1
    linarith [(abs_le.1 h2).2]
  have hp := LQGMetric.MarkovVer2.lintegral_ball_sq_le hwc h0 hA1
  have hD : ∀ z, fderiv ℝ (fun z => v (z + (-2 * Complex.I))) z =
      fderiv ℝ v (z + (-2 * Complex.I)) := fun z => fderiv_comp_add_right _
  have hfi : Integrable fun z => ‖fderiv ℝ v z‖ ^ 2 := InteractingSLE.Sobolev.integrable_sq_fderiv
    (D := upperHalfPlaneOpens) hv
  have e1 : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (fun z => v (z + (-2 * Complex.I))) z‖ ^ 2) =
      ENNReal.ofReal (2 * Real.pi * energyC v) := by
    simp only [hD]
    rw [lintegral_add_right_eq_self fun z => ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2),
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun z => sq_nonneg _), energyC]
    congr 1; field_simp
  rw [e1] at hp
  exact hp

theorem integrable_sq {v : ℂ → ℝ} (h1 : Continuous v) (h2 : HasCompactSupport v) :
    Integrable fun z => v z ^ 2 :=
  (h1.memLp_of_hasCompactSupport (p := 2) h2).integrable_sq

/-- **Poincaré inequality** for smooth functions with compact support in the half-plane. -/
theorem poincare (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ zeroSpace QuantumZipper.H,
    ∫ z in Metric.ball (0 : ℂ) r, v z ^ 2 ≤ C * energyC v := by
  obtain ⟨A, hA1, hAr⟩ : ∃ A : ℝ, 1 ≤ A ∧ r + 2 ≤ A := ⟨max 1 (r + 2), le_max_left _ _, le_max_right _ _⟩
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hK : 0 ≤ A ^ 2 * A * (2 * Real.pi) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hA0) (by positivity)
  refine ⟨A ^ 2 * A * (2 * Real.pi), hK, fun v hv => ?_⟩
  have hvi : Integrable fun z => v z ^ 2 := integrable_sq hv.1.continuous hv.2.1
  have e2 : ENNReal.ofReal (∫ z in Metric.ball (0 : ℂ) r, v z ^ 2) ≤
      ∫⁻ z in Metric.ball (0 : ℂ) A, ENNReal.ofReal (v (z + (-2 * Complex.I)) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hvi.integrableOn (ae_of_all _ fun z => sq_nonneg _),
      ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_right_eq_self _ (-2 * Complex.I)]
    refine lintegral_mono fun z => ?_
    beta_reduce
    by_cases hz : z + (-2 * Complex.I) ∈ Metric.ball (0 : ℂ) r
    · rw [indicator_of_mem hz, indicator_of_mem]
      rw [mem_ball_zero_iff] at hz ⊢
      have := norm_sub_le (z + (-2 * Complex.I)) (-2 * Complex.I)
      rw [add_sub_cancel_right] at this
      have h2 : ‖(-2 * Complex.I : ℂ)‖ = 2 := by simp
      linarith
    · rw [indicator_of_notMem hz]; exact bot_le
  have e3 := e2.trans (poincare0 A hA1 hv)
  have hE : 0 ≤ energyC v := by
    unfold energyC
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hA0),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (sq_nonneg _) hA0)
      (mul_nonneg (by positivity) hE))] at e3
  linarith

/-- **The variance is at most the squared `L²` norm on the open set.** -/
theorem cov_le_sq (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Set ℂ, IsOpen V → V ⊆ QuantumZipper.H →
    ∀ φ : TestOn upperHalfPlaneOpens, support φ ⊆ Metric.ball 0 r →
      zeroGFFTestCov V φ φ ≤ C * ∫ z in V, φ z ^ 2 := by
  obtain ⟨C, hC, hP⟩ := poincare r
  refine ⟨C, hC, fun V hV hVH φ hφ => ?_⟩
  have hI : 0 ≤ ∫ z in V, φ z ^ 2 := integral_nonneg fun z => sq_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hI), ofReal_zeroGFFTestCov_eq_iSup hV hVH]
  refine iSup₂_le fun v hv => ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hv.2]
  have hvH : v ∈ zeroSpace QuantumZipper.H := ⟨hv.1.1, hv.1.2.1, hv.1.2.2.trans hVH⟩
  have h1 := hP v hvH
  set B := Metric.ball (0 : ℂ) r with hB
  have e : ∫ z, φ z * v z = ∫ z, (V.indicator φ z) * (B.indicator v z) := by
    congr 1; funext z
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz]
      by_cases hzB : z ∈ B
      · rw [indicator_of_mem hzB]
      · rw [notMem_support.1 fun h => hzB (hφ h), zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hv.1.2.2 h), mul_zero,
        indicator_of_notMem hz, zero_mul]
  have hφ2 : MemLp (V.indicator φ) 2 :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).indicator hV.measurableSet
  have hv2 : MemLp (B.indicator v) 2 :=
    (hv.1.1.continuous.memLp_of_hasCompactSupport hv.1.2.1).indicator measurableSet_ball
  have hcs : (∫ z, (V.indicator φ z) * (B.indicator v z)) ^ 2 ≤
      (∫ z, V.indicator φ z ^ 2) * ∫ z, B.indicator v z ^ 2 := by
    have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
      (f := fun x => |V.indicator φ x|) (g := fun x => |B.indicator v x|)
      (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun x => abs_nonneg _)
      (by rw [ENNReal.ofReal_ofNat]; exact hφ2.abs) (by rw [ENNReal.ofReal_ofNat]; exact hv2.abs)
    simp only [Real.rpow_two, sq_abs, ← abs_mul, ← Real.sqrt_eq_rpow] at this
    have h3 := (abs_integral_le_integral_abs
      (f := fun x => (V.indicator φ x) * (B.indicator v x))).trans this
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h4
  have i1 : ∫ z, V.indicator φ z ^ 2 = ∫ z in V, φ z ^ 2 := by
    rw [← integral_indicator hV.measurableSet]
    congr 1; funext z
    by_cases hz : z ∈ V <;> simp [hz]
  have i2 : ∫ z, B.indicator v z ^ 2 = ∫ z in B, v z ^ 2 := by
    rw [hB, ← integral_indicator measurableSet_ball]
    congr 1; funext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; norm_num
  rw [e]
  refine hcs.trans ?_
  rw [i1, i2]
  calc _ ≤ (∫ z in V, φ z ^ 2) * (C * energyC v) := mul_le_mul_of_nonneg_left h1 hI
    _ = _ := by ring

/-! ### Convergence -/

theorem tendsto_cov_zero {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ QuantumZipper.H)
    {φ : TestOn upperHalfPlaneOpens} {ψ : ℕ → TestOn upperHalfPlaneOpens}
    (hb : ∀ n z, |ψ n z| ≤ |φ z|) (h0 : ∀ z ∈ V, Tendsto (fun n => ψ n z) atTop (𝓝 0)) :
    Tendsto (fun n => zeroGFFTestCov V (ψ n) (ψ n)) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  obtain ⟨C, hC, hle⟩ := cov_le_sq r
  have hs : ∀ n, support (ψ n) ⊆ Metric.ball 0 r := fun n z hz => by
    refine hr (subset_tsupport _ fun h => hz ?_)
    have := hb n z
    rw [h, abs_zero] at this
    exact abs_nonpos_iff.1 this
  have hlim : Tendsto (fun n => ∫ z in V, ψ n z ^ 2) atTop (𝓝 (∫ _z in V, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun n => ((ψ n).continuous.pow 2).aestronglyMeasurable)
      (integrable_sq φ.continuous φ.hasCompactSupport).integrableOn
      (fun n => ae_of_all _ fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (φ z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb n z) 2
    · refine (ae_restrict_iff' hV.measurableSet).2 (ae_of_all _ fun z hz => ?_)
      simpa using (h0 z hz).pow 2
  rw [integral_zero] at hlim
  refine squeeze_zero (fun n => zeroGFFTestCov_self_nonneg hV hVH _)
    (fun n => hle V hV hVH (ψ n) (hs n)) ?_
  simpa using hlim.const_mul C

theorem cov_sq {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ QuantumZipper.H)
    (φ : TestOn upperHalfPlaneOpens) : zeroGFFTestCov V φ φ = ‖covVec V φ‖ ^ 2 := by
  rw [zeroGFFTestCov_eq_inner_covVec hV hVH, real_inner_self_eq_norm_sq]

/-- Convergence of the tests in the covariance norm. -/
theorem tendsto_cov {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ QuantumZipper.H)
    {φ : TestOn upperHalfPlaneOpens} {ψ : ℕ → TestOn upperHalfPlaneOpens}
    (h : Tendsto (fun n => zeroGFFTestCov V ⇑(ψ n - φ) ⇑(ψ n - φ)) atTop (𝓝 0)) :
    Tendsto (fun n => zeroGFFTestCov V (ψ n) (ψ n)) atTop (𝓝 (zeroGFFTestCov V φ φ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
        zeroGFFTestCov V ⇑(ψ n - ψ k) ⇑(ψ n - ψ k) ≤ ε := by
  have h1 : Tendsto (fun n => covVec V (ψ n)) atTop (𝓝 (covVec V φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    rw [Function.comp_apply, cov_sq hV hVH, covVec_sub hV hVH, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_, fun ε hε => ?_⟩
  · simp only [cov_sq hV hVH]
    exact ((continuous_norm.tendsto _).comp h1).pow 2
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h1.cauchySeq (√ε) (Real.sqrt_pos.2 hε)
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [cov_sq hV hVH, covVec_sub hV hVH, ← dist_eq_norm]
    calc _ ≤ √ε ^ 2 := pow_le_pow_left₀ dist_nonneg (hN n hn k hk).le 2
      _ = ε := Real.sq_sqrt hε.le

end IGBlueprint.Lib.N4_1Field
