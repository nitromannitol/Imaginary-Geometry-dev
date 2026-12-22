import IGBlueprint.Lib.N30_2FinC1Mom
import IGBlueprint.Lib.N22_1PDict

/-!
# Node 30.2, step C1: local Sobolev regularity of the conditional mean in the plane

The plane covariance of the mass zero part of `ζ cos(2π⟨·, ξ⟩)` is at most `C / (1 + |ξ|²)` (`trig_cov`).
With the second moments `Pl.sq` and Tonelli, the mean is almost surely in `H^{-1/8}` after a cutoff (`reg_step`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function
open scoped NNReal ENNReal Real RealInnerProductSpace ContDiff

namespace IGBlueprint.Lib.N30_2FinC1
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  LQGMetric.MarkovExt LQGMetric.MarkovGerm InteractingSLE.Sobolev IGBlueprint.Lib.N22_1PDict

/-- Cauchy–Schwarz on a closed ball. -/
theorem cs_ball {a w : ℂ → ℝ} (ha : Continuous a) (hw : Continuous w) (R : ℝ) :
    ∫ z in Metric.closedBall (0 : ℂ) R, |a z| * |w z| ≤
      √(∫ z in Metric.closedBall (0 : ℂ) R, a z ^ 2) * √(∫ z in Metric.closedBall (0 : ℂ) R, w z ^ 2) := by
  have hm : ∀ {u : ℂ → ℝ}, Continuous u → MemLp (fun z => |u z|) (ENNReal.ofReal 2)
      (volume.restrict (Metric.closedBall (0 : ℂ) R)) := fun {u} hu => by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq hu.abs.aestronglyMeasurable).2 ?_
    exact ((hu.abs.pow 2).continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Metric.closedBall (0 : ℂ) R))
    Real.HolderConjugate.two_two (f := fun x => |a x|) (g := fun x => |w x|)
    (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x => abs_nonneg _) (hm ha) (hm hw)
  simp only [Real.rpow_two, sq_abs] at h
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h

/-- The pairing with the mass zero part of a test. -/
theorem int_ctr {f : ℂ → ℝ} (hf : Continuous f) (φ : TestC) :
    ∫ z, f z * (ctr φ).1 z = ∫ z, (f z - ∫ y, f y * unitTest ⊤ y) * φ z := by
  have i1 : ∀ ψ : TestC, Integrable fun z => f z * ψ z := fun ψ =>
    (hf.mul ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  have e1 : ∀ z, f z * (ctr φ).1 z = f z * φ z - mass φ * (f z * unitTest ⊤ z) := fun z => by
    show f z * (φ z - mass φ * unitTest ⊤ z) = _
    ring
  have e2 : ∀ z, (f z - ∫ y, f y * unitTest ⊤ y) * φ z = f z * φ z - (∫ y, f y * unitTest ⊤ y) * φ z := fun z => by ring
  simp only [e1, e2]
  rw [integral_sub (i1 φ) ((i1 (unitTest ⊤)).const_mul _), integral_sub (i1 φ) ((integrable_testC φ).const_mul _),
    integral_const_mul, integral_const_mul]
  show _ - (∫ z, φ z) * _ = _
  ring

/-- The two estimates of a trigonometric pairing. -/
theorem trig_two (ζ : TestC) {R C : ℝ} (hR : tsupport ζ ⊆ Metric.closedBall 0 R) (hC : 0 ≤ C) {t : ℝ → ℝ}
    (ht : Continuous t) (htb : ∀ s, |t s| ≤ 1)
    (hibp : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ ξ : ℂ, ξ ≠ 0 →
      |∫ x, f x * t (2 * π * ⟪x, ξ⟫)| ≤ (2 * π * ‖ξ‖)⁻¹ * ∫ x, ‖fderiv ℝ f x‖) {f : ℂ → ℝ} (hf : f ∈ ZT) {c : ℝ}
    (h : ∫ z in Metric.closedBall (0 : ℂ) R, (f z - c) ^ 2 ≤ C * gradEnergy f) (ξ : ℂ) :
    let N := √(∫ z in Metric.closedBall (0 : ℂ) R, ζ z ^ 2)
    let D := √(∫ z in Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ ζ z‖ ^ 2)
    |∫ x, (f x - c) * (ζ x * t (2 * π * ⟪x, ξ⟫))| ≤ N * √C * √(gradEnergy f) ∧
      (0 < ‖ξ‖ → |∫ x, (f x - c) * (ζ x * t (2 * π * ⟪x, ξ⟫))| ≤
        ‖ξ‖⁻¹ * (N * √(2 * π) + D * √C) * √(gradEnergy f)) := by
  intro N D
  have hE : 0 ≤ gradEnergy f := by unfold gradEnergy; positivity
  have hfc : Continuous f := hf.1.continuous
  have hwc : Continuous fun x => f x - c := hfc.sub continuous_const
  have hDf : Continuous fun x => ‖fderiv ℝ f x‖ := (hf.1.continuous_fderiv (by simp)).norm
  have hDζ : Continuous fun x => ‖fderiv ℝ ζ x‖ := (ζ.contDiff.continuous_fderiv (by simp)).norm
  have htc : Continuous (fun x : ℂ => t (2 * π * ⟪x, ξ⟫)) :=
    ht.comp (continuous_const.mul (continuous_id.inner continuous_const))
  have hon : ∀ {u : ℂ → ℝ}, Continuous u → IntegrableOn u (Metric.closedBall 0 R) := fun hu =>
    hu.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hoff : ∀ {u : ℂ → ℝ}, (∀ x, x ∉ Metric.closedBall (0:ℂ) R → u x = 0) →
      ∫ x, u x = ∫ x in Metric.closedBall 0 R, u x := fun hu =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hu).symm
  have hw : √(∫ z in Metric.closedBall (0 : ℂ) R, (f z - c) ^ 2) ≤ √C * √(gradEnergy f) := by
    rw [← Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt h
  have hdf : √(∫ z in Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ f z‖ ^ 2) ≤ √(2 * π) * √(gradEnergy f) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have e : 2 * π * gradEnergy f = ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
      unfold gradEnergy; field_simp
    rw [e]
    exact setIntegral_le_integral (MarkovGermVer.integrable_norm_fderiv_sq hf.1 hf.2.1) (Eventually.of_forall fun z => sq_nonneg _)
  constructor
  · calc |∫ x, (f x - c) * (ζ x * t (2 * π * ⟪x, ξ⟫))|
        ≤ ∫ x, |(f x - c) * (ζ x * t (2 * π * ⟪x, ξ⟫))| := abs_integral_le_integral_abs
      _ = ∫ x in Metric.closedBall 0 R, |(f x - c) * (ζ x * t (2 * π * ⟪x, ξ⟫))| := hoff fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (hR h), zero_mul, mul_zero, abs_zero]
      _ ≤ ∫ x in Metric.closedBall 0 R, |ζ x| * |f x - c| := by
          refine integral_mono (hon (hwc.mul (ζ.continuous.mul htc)).abs) (hon (ζ.continuous.abs.mul hwc.abs)) fun x => ?_
          show |(f x - c) * (ζ x * t (2 * π * ⟪x, ξ⟫))| ≤ |ζ x| * |f x - c|
          rw [abs_mul, abs_mul]
          nlinarith [htb (2 * π * ⟪x, ξ⟫), mul_nonneg (abs_nonneg (f x - c)) (abs_nonneg (ζ x))]
      _ ≤ N * √(∫ z in Metric.closedBall (0 : ℂ) R, (f z - c) ^ 2) := cs_ball ζ.continuous hwc R
      _ ≤ N * (√C * √(gradEnergy f)) := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)
      _ = _ := by ring
  · intro hξ
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 hξ
    have hgd : ContDiff ℝ ∞ (fun x => (f x - c) * ζ x) := (hf.1.sub contDiff_const).mul ζ.contDiff
    have hgc : HasCompactSupport (fun x => (f x - c) * ζ x) := ζ.hasCompactSupport.mul_left
    have h1 := hibp _ hgd hgc ξ hξ0
    have heq : ∫ x, (f x - c) * (ζ x * t (2 * π * ⟪x, ξ⟫)) = ∫ x, ((f x - c) * ζ x) * t (2 * π * ⟪x, ξ⟫) := by
      congr 1; funext x; ring
    have hDg : ∀ x, ‖fderiv ℝ (fun x => (f x - c) * ζ x) x‖ ≤
        |ζ x| * |‖fderiv ℝ f x‖| + |‖fderiv ℝ ζ x‖| * |f x - c| := fun x => by
      have hfd : HasFDerivAt (fun x => f x - c) (fderiv ℝ f x) x :=
        ((hf.1.differentiable (by simp) x).hasFDerivAt).sub_const c
      rw [(hfd.fun_mul (ζ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm]
      linarith
    have h2 : ∫ x, ‖fderiv ℝ (fun x => (f x - c) * ζ x) x‖ ≤ (N * √(2 * π) + D * √C) * √(gradEnergy f) := by
      calc ∫ x, ‖fderiv ℝ (fun x => (f x - c) * ζ x) x‖
          = ∫ x in Metric.closedBall 0 R, ‖fderiv ℝ (fun x => (f x - c) * ζ x) x‖ := hoff fun x hx => by
            have : fderiv ℝ (fun x => (f x - c) * ζ x) x = 0 := by
              by_contra h
              exact hx (hR (closure_mono (support_mul_subset_right _ _) (support_fderiv_subset (𝕜 := ℝ) h)))
            rw [this, norm_zero]
        _ ≤ ∫ x in Metric.closedBall 0 R, (|ζ x| * |‖fderiv ℝ f x‖| + |‖fderiv ℝ ζ x‖| * |f x - c|) :=
            integral_mono (hon (hgd.continuous_fderiv (by simp)).norm)
              (hon ((ζ.continuous.abs.mul hDf.abs).add (hDζ.abs.mul hwc.abs))) hDg
        _ = _ := integral_add (hon (ζ.continuous.abs.mul hDf.abs)) (hon (hDζ.abs.mul hwc.abs))
        _ ≤ N * (√(2 * π) * √(gradEnergy f)) + D * (√C * √(gradEnergy f)) :=
            add_le_add ((cs_ball ζ.continuous hDf R).trans (mul_le_mul_of_nonneg_left hdf (Real.sqrt_nonneg _)))
              ((cs_ball hDζ hwc R).trans (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)))
        _ = _ := by ring
    have hinv : (2 * π * ‖ξ‖)⁻¹ ≤ ‖ξ‖⁻¹ :=
      inv_anti₀ hξ (le_mul_of_one_le_left hξ.le (by linarith [Real.two_le_pi]))
    rw [heq]
    refine h1.trans ((mul_le_mul hinv h2 (integral_nonneg fun _ => norm_nonneg _) (inv_nonneg.2 hξ.le)).trans
      (le_of_eq ?_))
    ring

/-- **The Fourier bound for the plane covariance.** -/
theorem trig_cov (ζ : TestC) : ∃ C, 0 ≤ C ∧ ∀ ξ,
    planeCov (ctr (cosTest ζ ξ)).1 (ctr (cosTest ζ ξ)).1 ≤ C / (1 + ‖ξ‖ ^ 2) ∧
      planeCov (ctr (sinTest ζ ξ)).1 (ctr (sinTest ζ ξ)).1 ≤ C / (1 + ‖ξ‖ ^ 2) := by
  obtain ⟨R, hR⟩ := ζ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC, hsub⟩ := local_sub (unitTest ⊤) (N25_2Pin.mass_unitTest top_ne) R
  set N := √(∫ z in Metric.closedBall (0 : ℂ) R, ζ z ^ 2) with hN
  set D := √(∫ z in Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ ζ z‖ ^ 2) with hD
  refine ⟨2 * ((N * √C) ^ 2 + (N * √(2 * π) + D * √C) ^ 2), by positivity, fun ξ => ⟨?_, ?_⟩⟩
  · refine planeCov_le (ctr _).2 (by positivity) fun f hf => ?_
    have h := trig_two ζ hR hC Real.continuous_cos Real.abs_cos_le_one
      (fun f hf hfc ξ hξ => abs_integral_mul_cos_le hf hfc hξ) hf (hsub f hf) ξ
    rw [int_ctr hf.1.continuous]
    exact sq_le_of_two_bounds (by unfold gradEnergy; positivity) (norm_nonneg _) h.1 h.2
  · refine planeCov_le (ctr _).2 (by positivity) fun f hf => ?_
    have h := trig_two ζ hR hC Real.continuous_sin Real.abs_sin_le_one
      (fun f hf hfc ξ hξ => abs_integral_mul_sin_le hf hfc hξ) hf (hsub f hf) ξ
    rw [int_ctr hf.1.continuous]
    exact sq_le_of_two_bounds (by unfold gradEnergy; positivity) (norm_nonneg _) h.1 h.2

/-- A constant is locally regular. -/
theorem reg_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (ζ : PlaneTest) : negSobolevSq ε (regular ⊤ fun _ => c) ζ < ⊤ := by
  have he : regular ⊤ (fun _ => c) = Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤ := by
    ext φ
    rw [N25_2.regular_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _),
      Distribution.ofFun_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
    simp only [smul_eq_mul, mul_comm]
  rw [he]
  exact isLocNegSobolev_ofFun contDiffOn_const hε ζ

section Tonelli

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → PlaneField}

theorem meas_four (hT : ∀ φ : PlaneTest, Measurable fun o => T o φ) (ζ : PlaneTest) (s : ℝ) :
    Measurable (uncurry fun (o : Ω) (ξ : ℂ) => ENNReal.ofReal (fourierSq (T o) ζ ξ * sobWeight s ξ)) := by
  have h1 : Measurable (uncurry fun (ξ : ℂ) (o : Ω) => fourierSq (T o) ζ ξ * sobWeight s ξ) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun o => (continuous_fourierSq (T o) ζ).mul (continuous_sobWeight _))
      (fun ξ => (((hT (cosTest ζ ξ)).pow_const 2).add ((hT (sinTest ζ ξ)).pow_const 2)).mul_const _)
  exact ENNReal.measurable_ofReal.comp (h1.comp measurable_swap)

/-- Second moments of order `1 / (1 + |ξ|²)` give local Sobolev regularity. -/
theorem sob_of [SFinite P] (hT : ∀ φ : PlaneTest, Measurable fun o => T o φ) (ζ : PlaneTest) {C ε : ℝ} (hC0 : 0 ≤ C)
    (hε : 0 < ε) (hC : ∀ ξ, ∫⁻ o, ENNReal.ofReal (T o (cosTest ζ ξ) ^ 2) ∂P ≤ ENNReal.ofReal (C / (1 + ‖ξ‖ ^ 2)) ∧
      ∫⁻ o, ENNReal.ofReal (T o (sinTest ζ ξ) ^ 2) ∂P ≤ ENNReal.ofReal (C / (1 + ‖ξ‖ ^ 2))) :
    ∀ᵐ o ∂P, negSobolevSq ε (T o) ζ < ⊤ := by
  have hm := meas_four hT ζ (-ε)
  refine ae_lt_top (f := fun o => negSobolevSq ε (T o) ζ) hm.lintegral_prod_right' (ne_of_lt ?_)
  unfold negSobolevSq
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hint : Integrable (fun ξ : ℂ => 2 * C * (1 + ‖ξ‖ ^ 2) ^ (-(2 + 2 * ε) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq (by simp; linarith)).const_mul _
  refine lt_of_le_of_lt (lintegral_mono fun ξ => ?_) hint.lintegral_lt_top
  have hsw := (sobWeight_pos (-ε) ξ).le
  have hr : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hw : (1 + ‖ξ‖ ^ 2) ^ (-(2 + 2 * ε) / 2) = (1 + ‖ξ‖ ^ 2)⁻¹ * sobWeight (-ε) ξ := by
    rw [sobWeight, show -(2 + 2 * ε) / 2 = -1 + -ε by ring, Real.rpow_add hr, Real.rpow_neg_one]
  calc ∫⁻ o, ENNReal.ofReal (fourierSq (T o) ζ ξ * sobWeight (-ε) ξ) ∂P
      = ∫⁻ o, (ENNReal.ofReal (T o (cosTest ζ ξ) ^ 2) + ENNReal.ofReal (T o (sinTest ζ ξ) ^ 2)) *
          ENNReal.ofReal (sobWeight (-ε) ξ) ∂P := lintegral_congr fun o => by
        rw [ENNReal.ofReal_mul (fourierSq_nonneg _ _ _), fourierSq, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    _ = (∫⁻ o, ENNReal.ofReal (T o (cosTest ζ ξ) ^ 2) ∂P + ∫⁻ o, ENNReal.ofReal (T o (sinTest ζ ξ) ^ 2) ∂P) *
          ENNReal.ofReal (sobWeight (-ε) ξ) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (((hT (cosTest ζ ξ)).pow_const 2).ennreal_ofReal)]
    _ ≤ (ENNReal.ofReal (C / (1 + ‖ξ‖ ^ 2)) + ENNReal.ofReal (C / (1 + ‖ξ‖ ^ 2))) *
          ENNReal.ofReal (sobWeight (-ε) ξ) := by
        gcongr
        · exact (hC ξ).1
        · exact (hC ξ).2
    _ = ENNReal.ofReal (2 * C * (1 + ‖ξ‖ ^ 2) ^ (-(2 + 2 * ε) / 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), hw]
        congr 1; ring

end Tonelli

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {h M : Ω → PlaneField} {A : Ω → Window}

/-- **The field `reg` of `PlaneMean`**, for every exponent. -/
theorem Pl.reg (H : Pl G P r h M A) {ε : ℝ} (hε : 0 < ε) (ζ : PlaneTest) : ∀ᵐ x ∂P, negSobolevSq ε (M x) ζ < ⊤ := by
  obtain ⟨N, hN, hNe⟩ : AEMeasurable M P := H.hs.2.1
  obtain ⟨C, hC0, hC⟩ := trig_cov ζ
  have hap : ∀ φ : PlaneTest, Measurable fun x => nf (N x) φ := fun φ => by
    simp only [nf_apply]; exact (LQGMetric.measurable_distOn_apply _).comp hN
  have hsq : ∀ (φ : PlaneTest) (c : ℝ), planeCov (ctr φ).1 (ctr φ).1 ≤ c →
      ∫⁻ x, ENNReal.ofReal (nf (N x) φ ^ 2) ∂P ≤ ENNReal.ofReal (4 * c) := fun φ c hc => by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((H.sq φ).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    filter_upwards [hNe] with x hx
    rw [hx]
  have h1 : ∀ᵐ x ∂P, negSobolevSq ε (nf (N x)) ζ < ⊤ :=
    sob_of hap ζ (C := 4 * C) (by positivity) hε fun ξ => by
      rw [mul_div_assoc]; exact ⟨hsq _ _ (hC ξ).1, hsq _ _ (hC ξ).2⟩
  filter_upwards [h1, hNe] with x h2 h3
  have e : M x = nf (M x) + regular ⊤ fun _ => M x (unitTest ⊤) := by
    show M x = shift (nf (M x)) (M x (unitTest ⊤))
    ext φ
    unfold nf
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  rw [e]
  refine lt_of_le_of_lt (negSobolevSq_add_le _ _ _ _) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) (h3 ▸ h2), ENNReal.mul_lt_top (by simp) (reg_const hε _ ζ)⟩)

/-- `Pl.reg` for every space, with the exponent of `PlaneMean`. -/
theorem reg_step {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℝ) (h M : Ω → PlaneField) (A : Ω → Window) (H : Pl G P r h M A) (ζ : PlaneTest) :
    ∀ᵐ x ∂P, negSobolevSq (1/8) (M x) ζ < ⊤ := H.reg (by norm_num) ζ

end IGBlueprint.Lib.N30_2FinC1
