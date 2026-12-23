import IGBlueprint.Lib.N11_1FinTrB

/-! # Node 11.1: the trace bound, conclusion

* `Cut`: a cutoff which moves functions of `D` into `V`.
* `trace_le`: the trace of `cov D - cov V` along tests where the cutoff is one.
* `pair_sq_le`: the pairing of a test with a function of finite energy. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec covVec_mem inner_covVec_gradFeat)
open InteractingSLE.LocalSets
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

variable {D V : Set ℂ}

/-- A cutoff which moves the functions of `D` into `V`, whose gradient is controlled by the
energy. -/
structure Cut (D V : Set ℂ) (χ : ℂ → ℝ) (C : ℝ) : Prop where
  le : ∀ z, |χ z| ≤ 1
  diff : ∀ z ∈ D, DifferentiableAt ℝ χ z
  mem : ∀ f ∈ zeroSpace D, (fun z => χ z * f z) ∈ zeroSpace V
  off : ∀ z ∈ D, z ∉ V → fderiv ℝ χ z = 0
  nonneg : 0 ≤ C
  bound : ∀ f ∈ zeroSpace D, ∫⁻ z in V, ENNReal.ofReal (‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2) ≤
    ENNReal.ofReal (C * energyC f)

theorem pair_sq_le (hV : IsOpen V) (hVH : V ⊆ H) {v : ℂ → ℝ} (hv : v ∈ zeroSpace V)
    (φ : TestOn upperHalfPlaneOpens) :
    (∫ z, v z * φ z) ^ 2 ≤ energyC v * zeroGFFTestCov V φ φ := by
  rw [← inner_pair hV hVH hv, zeroGFFTestCov_eq_inner_covVec hV hVH, real_inner_self_eq_norm_sq,
    ← norm_gradFeat_sq_eq_energyC hv, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem memLp_grad {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) : MemLp (gradVal f) 2 (gradMeasure D) :=
  memLp_gradVal ((isDNSpace_zeroSpace D).smooth f hf) ((isDNSpace_zeroSpace D).energy f hf)

variable {χ : ℂ → ℝ} {C : ℝ}

theorem weight_meas : Measurable fun z => ‖fderiv ℝ χ z‖ ^ 2 :=
  ((measurable_fderiv ℝ χ).norm.pow_const 2)

theorem Cut.integrable (hc : Cut D V χ C) {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) :
    IntegrableOn (fun z => ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2) V := by
  refine ⟨(weight_meas.mul (hf.1.continuous.measurable.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (hc.bound f hf).trans_lt ENNReal.ofReal_lt_top

theorem Cut.int_le (hc : Cut D V χ C) {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) :
    ∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2 ≤ C * energyC f := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hc.integrable hf).1]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc.nonneg ?_) (hc.bound f hf)
  rw [← norm_gradFeat_sq_eq_energyC hf]
  exact sq_nonneg _

/-- The energy of a cut function. -/
theorem Cut.energy (hc : Cut D V χ C) (hD : IsOpen D) (hVD : V ⊆ D) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace D) :
    energyC (fun z => χ z * f z) = (2 * Real.pi)⁻¹ * (∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2) +
      ⟪gradFeat D f, gradFeat D fun z => χ z * (χ z * f z)⟫ := by
  have h1 := hc.mem f hf
  have h1D := zeroSpace_mono hVD h1
  have h2 := hc.mem _ h1D
  have h2D := zeroSpace_mono hVD h2
  have hfd : ∀ z, DifferentiableAt ℝ f z := fun z => (hf.1.differentiable (by simp)) z
  have e1 : energyC (fun z => χ z * f z) =
      (2 * Real.pi)⁻¹ * ∫ z in D, ‖fderiv ℝ (fun z => χ z * f z) z‖ ^ 2 :=
    (energy_eq_of_tsupport_subset h1D.2.2).symm
  have e2 : ∫ z in D, ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2 = ∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2 := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hVD fun z hz => ?_)
    rw [hc.off z hz.1 hz.2]
    simp
  have hp : ∀ z ∈ D, ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2 = ‖fderiv ℝ (fun z => χ z * f z) z‖ ^ 2 -
      gradInner f (fun z => χ z * (χ z * f z)) z := fun z hz => by
    have d1 := hc.diff z hz
    have d2 : DifferentiableAt ℝ (fun z => χ z * f z) z := d1.mul (hfd z)
    rw [norm_sq_clm_complex, norm_sq_clm_complex, gradInner, fderiv_fun_mul d1 d2,
      fderiv_fun_mul d1 (hfd z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have i1 : Integrable fun z => ‖fderiv ℝ (fun z => χ z * f z) z‖ ^ 2 := by
    have := integrable_gradInner_K3 (h1.1.of_le (by simp)) (h1.1.of_le (by simp)) h1.2.1
    refine this.congr (Eventually.of_forall fun z => ?_)
    exact (norm_fderiv_sq_eq_gradInner _ z).symm
  have i2 : Integrable (gradInner f fun z => χ z * (χ z * f z)) :=
    integrable_gradInner_K3 (hf.1.of_le (by simp)) (h2.1.of_le (by simp)) h2.2.1
  rw [HeatSq.inner_gradFeat_eq (memLp_grad hf) (memLp_grad h2D), ← mul_add, e1, ← e2,
    setIntegral_congr_fun hD.measurableSet hp, integral_sub i1.integrableOn i2.integrableOn,
    sub_add_cancel]

theorem Cut.energy_le (hc : Cut D V χ C) {f : ℂ → ℝ} (hV : IsOpen V) (hVD : V ⊆ D)
    (hf : f ∈ zeroSpace D) : energyC (fun z => χ z * f z) ≤ (2 + C) * energyC f := by
  have h1 := hc.mem f hf
  have h1D := zeroSpace_mono hVD h1
  have hfd : ∀ z, DifferentiableAt ℝ f z := fun z => (hf.1.differentiable (by simp)) z
  have e1 : energyC (fun z => χ z * f z) =
      (2 * Real.pi)⁻¹ * ∫ z in V, ‖fderiv ℝ (fun z => χ z * f z) z‖ ^ 2 :=
    (energy_eq_of_tsupport_subset h1.2.2).symm
  have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
    have := integrable_gradInner_K3 (hf.1.of_le (by simp)) (hf.1.of_le (by simp)) hf.2.1
    refine this.congr (Eventually.of_forall fun z => ?_)
    exact (norm_fderiv_sq_eq_gradInner _ z).symm
  have hp : ∀ z ∈ V, ‖fderiv ℝ (fun z => χ z * f z) z‖ ^ 2 ≤
      2 * ‖fderiv ℝ f z‖ ^ 2 + 2 * (‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2) := fun z hz => by
    rw [fderiv_fun_mul (hc.diff z (hVD hz)) (hfd z)]
    have a1 := norm_add_le (χ z • fderiv ℝ f z) (f z • fderiv ℝ χ z)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at a1
    have a2 : |χ z| * ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hc.le z)
    have a3 := a1.trans (add_le_add a2 le_rfl)
    have a4 := pow_le_pow_left₀ (norm_nonneg _) a3 2
    refine a4.trans ?_
    have a5 : (|f z| * ‖fderiv ℝ χ z‖) ^ 2 = ‖fderiv ℝ χ z‖ ^ 2 * f z ^ 2 := by
      rw [mul_pow, sq_abs, mul_comm]
    rw [← a5]
    nlinarith [sq_nonneg (‖fderiv ℝ f z‖ - |f z| * ‖fderiv ℝ χ z‖)]
  have hi1 : IntegrableOn (fun z => ‖fderiv ℝ (fun z => χ z * f z) z‖ ^ 2) V := by
    have := integrable_gradInner_K3 (h1.1.of_le (by simp)) (h1.1.of_le (by simp)) h1.2.1
    refine (this.congr (Eventually.of_forall fun z => ?_)).integrableOn
    exact (norm_fderiv_sq_eq_gradInner _ z).symm
  have h2 : ∫ z in V, ‖fderiv ℝ (fun z => χ z * f z) z‖ ^ 2 ≤
      2 * (∫ z, ‖fderiv ℝ f z‖ ^ 2) + 2 * (C * energyC f) := by
    refine (setIntegral_mono_on hi1 ((hi.integrableOn.const_mul 2).add
      ((hc.integrable hf).const_mul 2)) hV.measurableSet hp).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hi.integrableOn.const_mul 2) ((hc.integrable hf).const_mul 2),
      integral_const_mul, integral_const_mul]
    have b1 := hc.int_le hf
    have b2 := setIntegral_le_integral (s := V) hi (Eventually.of_forall fun z => sq_nonneg _)
    linarith
  rw [e1]
  have h0 : 0 ≤ C * energyC f := mul_nonneg hc.nonneg
    (by rw [← norm_gradFeat_sq_eq_energyC hf]; exact sq_nonneg _)
  have hpi : (2 * Real.pi)⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  refine h3.trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  have h4 : (2 * Real.pi)⁻¹ * 2 * (C * energyC f) ≤ C * energyC f := mul_le_of_le_one_left h0 hpi
  have h5 : (2 * Real.pi)⁻¹ * 2 * (∫ z, ‖fderiv ℝ f z‖ ^ 2) = 2 * energyC f := by
    rw [energyC]; ring
  linarith

/-! ### The trace -/

theorem exists_eval (_hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D) {x : ℂ}
    (hx : x ∈ V) : ∃ R : GradSpace D, ∀ e g, Rep D V e g → g x = ⟪e, R⟫ := by
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hV x hx
  have hB' : Metric.closedBall x (δ / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hB
  have hδ2 : 0 < δ / 2 := by linarith
  set ψ := HarmLoc.unitBump (δ / 2) hδ2 x
  have hs : tsupport (ψ : ℂ → ℝ) ⊆ V := (HarmLoc.tsupport_unitBump _ hδ2 x).trans hB'
  refine ⟨covVec D ψ, fun e g hg => ?_⟩
  have h1 := hg.2 ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hs.trans (hVD.trans hDH)⟩ hs
  rw [← HarmLoc.integral_mul_unitBump hV hg.1 hδ2 hB']
  exact h1.symm

/-- The value at a point of the representative. -/
def evalV (D V : Set ℂ) (x : ℂ) : GradSpace D := by
  classical
  exact if h : ∃ R : GradSpace D, ∀ e g, Rep D V e g → g x = ⟪e, R⟫ then h.choose else 0

theorem evalV_eq (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D) {x : ℂ}
    (hx : x ∈ V) {e : GradSpace D} {g : ℂ → ℝ} (hg : Rep D V e g) : g x = ⟪e, evalV D V x⟫ := by
  have h := exists_eval hD hDH hV hVD hx
  rw [evalV, dite_eq_left h]
  exact h.choose_spec e g hg

theorem weight_int {g : ℂ → ℝ} (hgm : AEMeasurable g (volume.restrict V)) {f : ℕ → ℂ → ℝ}
    (hfm : ∀ n, Measurable (f n)) {w : ℂ → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hwm : Measurable w)
    (hfi : ∀ n, IntegrableOn (fun z => w z * f n z ^ 2) V)
    (hl : Tendsto (fun n => ∫⁻ z in V, ENNReal.ofReal (w z * (f n z - g z) ^ 2)) atTop (𝓝 0)) :
    IntegrableOn (fun z => w z * g z ^ 2) V ∧
    Tendsto (fun n => ∫ z in V, w z * f n z ^ 2) atTop (𝓝 (∫ z in V, w z * g z ^ 2)) := by
  have hsq : ∀ (u : ℂ → ℝ) z, (√(w z) * u z) ^ 2 = w z * u z ^ 2 := fun u z => by
    rw [mul_pow, Real.sq_sqrt (hw0 z)]
  have hum : ∀ n, AEStronglyMeasurable (fun z => √(w z) * f n z) (volume.restrict V) := fun n =>
    (hwm.sqrt.mul (hfm n)).aestronglyMeasurable
  have hgm' : AEStronglyMeasurable (fun z => √(w z) * g z) (volume.restrict V) :=
    (hwm.sqrt.aemeasurable.mul hgm).aestronglyMeasurable
  have hu : ∀ n, MemLp (fun z => √(w z) * f n z) 2 (volume.restrict V) := fun n => by
    rw [memLp_two_iff_integrable_sq (hum n)]
    simp_rw [hsq (f n)]
    exact hfi n
  obtain ⟨n₀, hn₀⟩ := (hl.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  have hd : MemLp (fun z => √(w z) * f n₀ z - √(w z) * g z) 2 (volume.restrict V) := by
    have hdm : AEStronglyMeasurable (fun z => √(w z) * f n₀ z - √(w z) * g z)
        (volume.restrict V) := (hum n₀).sub hgm'
    rw [memLp_two_iff_integrable_sq hdm]
    have e : ∀ z, (√(w z) * f n₀ z - √(w z) * g z) ^ 2 = w z * (f n₀ z - g z) ^ 2 := fun z => by
      rw [← mul_sub, mul_pow, Real.sq_sqrt (hw0 z)]
    simp_rw [e]
    refine ⟨(hwm.aemeasurable.mul (((hfm n₀).aemeasurable.sub hgm).pow_const 2)).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
      mul_nonneg (hw0 z) (sq_nonneg _))]
    exact hn₀.trans ENNReal.one_lt_top
  have hg : MemLp (fun z => √(w z) * g z) 2 (volume.restrict V) := by
    refine ((hu n₀).sub hd).ae_eq (Eventually.of_forall fun z => ?_)
    simp
  have hgi : IntegrableOn (fun z => w z * g z ^ 2) V := by
    have := (memLp_two_iff_integrable_sq hgm').1 hg
    simp_rw [hsq g] at this
    exact this
  refine ⟨hgi, ?_⟩
  have hn : ∀ (u : ℂ → ℝ) (h : MemLp (fun z => √(w z) * u z) 2 (volume.restrict V)),
      ‖h.toLp _‖ ^ 2 = ∫ z in V, w z * u z ^ 2 := fun u h => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with z hz
    rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hsq]
  have h1 : Tendsto (fun n => (hu n).toLp _) atTop (𝓝 (hg.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : ∀ n, ‖(hu n).toLp _ - hg.toLp _‖ ^ 2 =
        (∫⁻ z in V, ENNReal.ofReal (w z * (f n z - g z) ^ 2)).toReal := fun n => by
      have h3 : MemLp (fun z => √(w z) * (f n z - g z)) 2 (volume.restrict V) :=
        ((hu n).sub hg).ae_eq (Eventually.of_forall fun z => by simp [mul_sub])
      have h4 : (hu n).toLp _ - hg.toLp _ = h3.toLp _ := by
        rw [← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => by simp [mul_sub])
      have h9 : AEStronglyMeasurable (fun z => w z * (f n z - g z) ^ 2) (volume.restrict V) :=
        (hwm.aemeasurable.mul (((hfm n).aemeasurable.sub hgm).pow_const 2)).aestronglyMeasurable
      rw [h4, hn _ h3, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
        mul_nonneg (hw0 z) (sq_nonneg _)) h9]
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
    have h6 : Tendsto (fun n => ‖(hu n).toLp _ - hg.toLp _‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [h2]; exact h5
    have h7 := (Real.continuous_sqrt.tendsto 0).comp h6
    rw [Real.sqrt_zero] at h7
    refine h7.congr fun n => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have h8 := h1.norm.pow 2
  rw [hn g hg] at h8
  exact h8.congr fun n => hn _ (hu n)

/-- Along tests where the cutoff is one, a vector of `Perp D V` has small coordinates. -/
theorem sum_le (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D) (hc : Cut D V χ C)
    {r : ℕ} (Φ : Fin r → TestOn upperHalfPlaneOpens) (hs : ∀ i z, Φ i z ≠ 0 → χ z = 1)
    (ho : ∀ i j, zeroGFFTestCov V (Φ i) (Φ j) = if i = j then 1 else 0) {e : GradSpace D}
    (he : e ∈ Perp D V) {g : ℂ → ℝ} (hg : Rep D V e g) :
    IntegrableOn (fun z => ‖fderiv ℝ χ z‖ ^ 2 * g z ^ 2) V ∧
    ∑ i, ⟪e, covVec D (Φ i)⟫ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * g z ^ 2 := by
  obtain ⟨f, hf, hfe⟩ := exists_seq hD he.1
  have hgm : AEMeasurable g (volume.restrict V) :=
    ContinuousOn.aemeasurable (fun z hz => (hg.1 z hz).1.continuousAt.continuousWithinAt)
      hV.measurableSet
  obtain ⟨h1, h2⟩ := weight_int hgm (fun n => (hf n).1.continuous.measurable)
    (fun z => sq_nonneg _) weight_meas (fun n => hc.integrable (hf n))
    (weight_limit hD hDH hV hVD hg hf hfe (fun z => sq_nonneg _) weight_meas hc.nonneg hc.bound)
  refine ⟨h1, ?_⟩
  have hon : Orthonormal ℝ fun i => covVec V (Φ i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← zeroGFFTestCov_eq_inner_covVec hV (hVD.trans hDH), ho]
  have h3 : ∀ n, ∑ i, ⟪gradFeat D (f n), covVec D (Φ i)⟫ ^ 2 ≤
      (2 * Real.pi)⁻¹ * (∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * f n z ^ 2) +
        ‖gradFeat D (f n) - e‖ * ((2 + C) * ‖gradFeat D (f n)‖) := by
    intro n
    have hu := hc.mem _ (hf n)
    have huD := zeroSpace_mono hVD hu
    have hu2 := hc.mem _ huD
    have hu2D := zeroSpace_mono hVD hu2
    have a1 : ∀ i, ⟪gradFeat D (f n), covVec D (Φ i)⟫ =
        ⟪covVec V (Φ i), gradFeat V fun z => χ z * f n z⟫ := fun i => by
      rw [inner_pair hD hDH (hf n), real_inner_comm, inner_pair hV (hVD.trans hDH) hu]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      beta_reduce
      by_cases h0 : Φ i z = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [hs i z h0, one_mul]
    simp_rw [a1]
    have a2 := hon.sum_inner_products_le (gradFeat V fun z => χ z * f n z) (s := Finset.univ)
    simp_rw [Real.norm_eq_abs, sq_abs] at a2
    refine a2.trans ?_
    rw [norm_gradFeat_sq_eq_energyC hu, hc.energy hD hVD (hf n)]
    refine add_le_add le_rfl ?_
    have a3 : ⟪gradFeat D (f n), gradFeat D fun z => χ z * (χ z * f n z)⟫ =
        ⟪gradFeat D (f n) - e, gradFeat D fun z => χ z * (χ z * f n z)⟫ := by
      rw [inner_sub_left, inner_grad hu2 he, sub_zero]
    rw [a3]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hC := hc.nonneg
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_gradFeat_sq_eq_energyC hu2D, mul_pow, norm_gradFeat_sq_eq_energyC (hf n)]
    calc _ ≤ (2 + C) * energyC (fun z => χ z * f n z) := hc.energy_le hV hVD huD
      _ ≤ (2 + C) * ((2 + C) * energyC (f n)) :=
          mul_le_mul_of_nonneg_left (hc.energy_le hV hVD (hf n)) (by linarith)
      _ = _ := by ring
  have h4 : Tendsto (fun n => ∑ i, ⟪gradFeat D (f n), covVec D (Φ i)⟫ ^ 2) atTop
      (𝓝 (∑ i, ⟪e, covVec D (Φ i)⟫ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (hfe.inner (𝕜 := ℝ) tendsto_const_nhds).pow 2
  have h5 := (h2.const_mul (2 * Real.pi)⁻¹).add
    ((tendsto_iff_norm_sub_tendsto_zero.1 hfe).mul (hfe.norm.const_mul (2 + C)))
  rw [zero_mul, add_zero] at h5
  exact le_of_tendsto_of_tendsto' h4 h5 h3

/-- **The trace bound.** -/
theorem trace_le (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D) (hc : Cut D V χ C)
    {m : ℂ → ℝ} (hm0 : ∀ z, 0 ≤ m z) (hmi : IntegrableOn (fun z => ‖fderiv ℝ χ z‖ ^ 2 * m z) V)
    (hm : ∀ e ∈ Perp D V, ∀ g, Rep D V e g → ∀ z ∈ V, fderiv ℝ χ z ≠ 0 → g z ^ 2 ≤ m z * ‖e‖ ^ 2)
    {r : ℕ} (Φ : Fin r → TestOn upperHalfPlaneOpens) (hs : ∀ i z, Φ i z ≠ 0 → χ z = 1)
    (ho : ∀ i j, zeroGFFTestCov V (Φ i) (Φ j) = if i = j then 1 else 0) :
    ∑ i, (zeroGFFTestCov D (Φ i) (Φ i) - zeroGFFTestCov V (Φ i) (Φ i)) ≤
      (2 * Real.pi)⁻¹ * ∫ z in V, ‖fderiv ℝ χ z‖ ^ 2 * m z := by
  classical
  set h : Perp D V →ₗ[ℝ] ℂ → ℝ :=
    { toFun := fun e x => if x ∈ V then ⟪(e : GradSpace D), evalV D V x⟫ else 0
      map_add' := fun e e' => by
        funext x
        by_cases hx : x ∈ V <;> simp [hx, inner_add_left]
      map_smul' := fun a e => by
        funext x
        by_cases hx : x ∈ V <;> simp [hx, inner_smul_left] } with hh
  have hrep : ∀ e : Perp D V, ∃ g, Rep D V e g ∧ ∀ x ∈ V, h e x = g x := fun e => by
    obtain ⟨g, hg⟩ := exists_harm hD hDH hV hVD e.2
    refine ⟨g, hg, fun x hx => ?_⟩
    rw [evalV_eq hD hDH hV hVD hx hg]
    simp [hh, hx]
  have hpi : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  have hval : ∀ e : Perp D V, IntegrableOn (fun z => (2 * Real.pi)⁻¹ * ‖fderiv ℝ χ z‖ ^ 2 *
      h e z ^ 2) V ∧ ∑ i, ⟪e, (⟨resid D V (Φ i), resid_mem hVD _⟩ : Perp D V)⟫ ^ 2 ≤
        ∫ z in V, (2 * Real.pi)⁻¹ * ‖fderiv ℝ χ z‖ ^ 2 * h e z ^ 2 := fun e => by
    obtain ⟨g, hg, hge⟩ := hrep e
    obtain ⟨b1, b2⟩ := sum_le hD hDH hV hVD hc Φ hs ho e.2 hg
    have b3 : ∀ z ∈ V, (2 * Real.pi)⁻¹ * (‖fderiv ℝ χ z‖ ^ 2 * g z ^ 2) =
        (2 * Real.pi)⁻¹ * ‖fderiv ℝ χ z‖ ^ 2 * h e z ^ 2 := fun z hz => by
      rw [hge z hz, mul_assoc]
    refine ⟨IntegrableOn.congr_fun (b1.const_mul _) b3 hV.measurableSet, ?_⟩
    rw [← setIntegral_congr_fun hV.measurableSet b3, integral_const_mul]
    refine le_trans (le_of_eq ?_) b2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_resid e.2]
    rfl
  have key := trace_abs (μ := volume.restrict V)
    (fun i => (⟨resid D V (Φ i), resid_mem hVD _⟩ : Perp D V)) h
    (ω := fun z => (2 * Real.pi)⁻¹ * ‖fderiv ℝ χ z‖ ^ 2) (m := m)
    (fun z => by positivity) hm0 (fun e => (hval e).1)
    ((hmi.const_mul (2 * Real.pi)⁻¹).congr (Eventually.of_forall fun z => by simp only; ring))
    (fun e => (hval e).2) fun e x hx => by
      have hx1 : fderiv ℝ χ x ≠ 0 := fun h0 => hx (by simp [h0])
      by_cases hxV : x ∈ V
      · obtain ⟨g, hg, hge⟩ := hrep e
        rw [hge x hxV]
        exact hm e e.2 g hg x hxV hx1
      · have : h e x = 0 := by simp [hh, hxV]
        rw [this, zero_pow two_ne_zero]
        exact mul_nonneg (hm0 x) (sq_nonneg _)
  have h6 : ∀ i, ‖(⟨resid D V (Φ i), resid_mem hVD _⟩ : Perp D V)‖ ^ 2 =
      zeroGFFTestCov D (Φ i) (Φ i) - zeroGFFTestCov V (Φ i) (Φ i) := fun i =>
    resid_sq hD hDH hV hVD (Φ i)
  simp_rw [h6] at key
  refine key.trans_eq ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

end IGBlueprint.Lib.N11_1FinCov
