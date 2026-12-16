import IGBlueprint.Lib.GapTest

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

/-! # The occupation estimate for the regularized radial gap

For a pre-Brownian motion `B` and `U = gProc a m ε e x B`, the solution of
`U_t = x + e B_t + ∫₀ᵗ gDrift a m ε (U_r) dr`, and the localized drift integral
`J_η = ∫₀ᵗ cut2 η (U) |gDrift a m ε (U)|`, Dynkin's formula for the test function of
`GapTest` gives, uniformly in `ε ≤ η ≤ gLvl a m e`,
`E J_η(t) ≤ (48/p) (2η)^{1-p} R(t)` (`integral_gJ_le`), as in Leo's `Bessel.integral_regJ_le`. -/

namespace IGBlueprint.Lib.GapEst

open InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The regularized gap process driven by `B`. -/
def gProc (a m ε e x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pathSol (gDrift a m ε) x (fun s => e * realPath B ω s) (t : ℝ)

variable {a m ε e x : ℝ}

/-- The bound `a cot(ε/2) + |m|` of the regularized drift. -/
def dB (a m ε : ℝ) : ℝ := a * Real.cot (ε / 2) + |m|

theorem norm_gDrift_le (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (y : ℝ) :
    ‖gDrift a m ε y‖ ≤ dB a m ε := by
  rw [Real.norm_eq_abs]; exact abs_gDrift_le ha hε hεπ y

theorem gProc_eq_pathSol (ω : Ω) (r : ℝ) (hr : 0 ≤ r) :
    gProc a m ε e x B r.toNNReal ω = pathSol (gDrift a m ε) x (fun s => e * realPath B ω s) r := by
  simp only [gProc, Real.coe_toNNReal r hr]

theorem gProc_integralEq (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (ω : Ω) (t : ℝ≥0) :
    gProc a m ε e x B t ω
      = x + (∫ r in (0 : ℝ)..t, gDrift a m ε (gProc a m ε e x B r.toNNReal ω)) + B t ω • e := by
  have hw : Continuous (fun s => e * realPath B ω s) :=
    continuous_const.mul (continuous_realPath hBc ω)
  rw [gProc, pathSol_eq (admissible_gDrift ha hε hεπ) hw t.coe_nonneg]
  have : ∫ s in (0 : ℝ)..t, gDrift a m ε (pathSol (gDrift a m ε) x (fun s => e * realPath B ω s) s)
      = ∫ r in (0 : ℝ)..t, gDrift a m ε (gProc a m ε e x B r.toNNReal ω) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [gProc_eq_pathSol ω r hr.1]
  rw [this, smul_eq_mul]
  simp only [realPath, Real.toNNReal_coe]
  ring

theorem continuous_gProc (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (ω : Ω) : Continuous (gProc a m ε e x B · ω) :=
  QuantumZipper.Dynkin.continuous_of_integralEq hBc (continuous_gDrift ha hε hεπ)
    (norm_gDrift_le ha hε hεπ) (gProc_integralEq hBc ha hε hεπ) ω

theorem gProc_measurable (𝓕 : Filtration ℝ≥0 mΩ) (hBad : ∀ t, Measurable[𝓕 t] (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (t : ℝ≥0) :
    Measurable[𝓕 t] (gProc a m ε e x B t) :=
  QuantumZipper.Dynkin.measurable_of_integralEq 𝓕 hBad hBc (lipschitzWith_gDrift ha hε hεπ)
    (norm_gDrift_le ha hε hεπ) (gProc_integralEq hBc ha hε hεπ) (continuous_gProc hBc ha hε hεπ) t

theorem gProc_measurable' (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (t : ℝ≥0) :
    Measurable (gProc a m ε e x B t) :=
  (gProc_measurable (natFilt hBm) (natFilt_adapted hBm) hBc ha hε hεπ t).mono
    ((natFilt hBm).le t) le_rfl

theorem continuous_gDrift_gProc (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (ω : Ω) :
    Continuous fun r : ℝ => gDrift a m ε (gProc a m ε e x B r.toNNReal ω) :=
  (continuous_gDrift ha hε hεπ).comp ((continuous_gProc hBc ha hε hεπ ω).comp
    continuous_real_toNNReal)

/-! ### The localized drift integral -/

/-- `J_η = ∫₀ᵗ cut2 η (U) |b(U)|`. -/
def gJ (a m ε e x η : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..t, cut2 η (gProc a m ε e x B r.toNNReal ω) *
    |gDrift a m ε (gProc a m ε e x B r.toNNReal ω)|

theorem continuous_cut2_gProc (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (η : ℝ) (ω : Ω) :
    Continuous fun r : ℝ => cut2 η (gProc a m ε e x B r.toNNReal ω) *
      |gDrift a m ε (gProc a m ε e x B r.toNNReal ω)| :=
  ((continuous_cut2 η).comp ((continuous_gProc hBc ha hε hεπ ω).comp continuous_real_toNNReal)).mul
    (continuous_gDrift_gProc hBc ha hε hεπ ω).abs

theorem gJ_nonneg (η : ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ gJ a m ε e x η B t ω :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ =>
    mul_nonneg (cut2_nonneg _ _) (abs_nonneg _)

theorem cut2_le_two (η y : ℝ) : cut2 η y ≤ 2 := by
  unfold cut2; linarith [cut_le_one η y, cut_le_one η (2 * π - y)]

theorem gJ_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (η : ℝ)
    (t : ℝ≥0) (ω : Ω) : gJ a m ε e x η B t ω ≤ 2 * dB a m ε * t := by
  have h := intervalIntegral.integral_mono_on t.coe_nonneg
    ((continuous_cut2_gProc (m := m) (e := e) (x := x) hBc ha hε hεπ η ω).intervalIntegrable 0 t)
    (intervalIntegrable_const (μ := volume) (c := 2 * dB a m ε)) fun r _ => by
      have h1 := cut2_le_two η (gProc a m ε e x B r.toNNReal ω)
      have h2 := norm_gDrift_le (m := m) ha hε hεπ (gProc a m ε e x B r.toNNReal ω)
      rw [Real.norm_eq_abs] at h2
      exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [gJ]; linarith

theorem gJ_measurable (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (η : ℝ) (t : ℝ≥0) :
    Measurable (gJ a m ε e x η B t) :=
  QuantumZipper.Dynkin.measurable_intervalIntegral_of_continuous
    (Y := fun r ω => cut2 η (gProc a m ε e x B r.toNNReal ω) *
      |gDrift a m ε (gProc a m ε e x B r.toNNReal ω)|)
    (fun _ => ((continuous_cut2 η).measurable.comp (gProc_measurable' hBm hBc ha hε hεπ _)).mul
      (continuous_abs.measurable.comp ((continuous_gDrift ha hε hεπ).measurable.comp
        (gProc_measurable' hBm hBc ha hε hεπ _))))
    (fun ω => continuous_cut2_gProc hBc ha hε hεπ η ω) 0 t

theorem integrable_gJ [IsFiniteMeasure P] (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (η : ℝ)
    (t : ℝ≥0) : Integrable (gJ a m ε e x η B t) P :=
  Integrable.of_bound (gJ_measurable hBm hBc ha hε hεπ η t).aestronglyMeasurable
    (2 * dB a m ε * t) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gJ_nonneg η t ω)]
      exact gJ_le hBc ha hε hεπ η t ω)

/-- Off the cut region the drift is bounded by `dB a m η`. -/
theorem abs_gDrift_le_cut2 (ha : 0 ≤ a) (hε : 0 < ε) {η : ℝ} (hεη : ε ≤ η) (hη : η ≤ π / 2)
    (y : ℝ) : |gDrift a m ε y| ≤ cut2 η y * |gDrift a m ε y| + dB a m η := by
  have hη0 : 0 < η := hε.trans_le hεη
  have hpi := pi_gt_two
  have hcot : 0 ≤ Real.cot (η / 2) := cot_half_nonneg hη0 (by linarith)
  have hdB : 0 ≤ dB a m η := by unfold dB; positivity
  by_cases hy : y ∈ Icc η (2 * π - η)
  · have hy' : y ∈ Icc ε (2 * π - ε) := ⟨hεη.trans hy.1, by linarith [hy.2]⟩
    have h1 := abs_cot_half_le_of_mem hη0 (by linarith) hy
    rw [gDrift_of_mem hy']
    have : |a * Real.cot (y / 2) - m| ≤ dB a m η := by
      unfold dB
      calc |a * Real.cot (y / 2) - m| ≤ |a * Real.cot (y / 2)| + |m| := abs_sub _ _
        _ = a * |Real.cot (y / 2)| + |m| := by rw [abs_mul, abs_of_nonneg ha]
        _ ≤ a * Real.cot (η / 2) + |m| := by gcongr
    have := mul_nonneg (cut2_nonneg η y) (abs_nonneg (a * Real.cot (y / 2) - m))
    linarith
  · have hc : 1 ≤ cut2 η y := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      unfold cut2
      rcases hy with h | h
      · rw [cut_eq_one hη0 h.le]; linarith [cut_nonneg η (2 * π - y)]
      · rw [cut_eq_one hη0 (by linarith : 2 * π - y ≤ η)]; linarith [cut_nonneg η y]
    have := mul_le_mul_of_nonneg_right hc (abs_nonneg (gDrift a m ε y))
    linarith

theorem integral_abs_gDrift_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε)
    {η : ℝ} (hεη : ε ≤ η) (hη : η ≤ π / 2) (t : ℝ≥0) (ω : Ω) :
    ∫ r in (0 : ℝ)..t, |gDrift a m ε (gProc a m ε e x B r.toNNReal ω)|
      ≤ gJ a m ε e x η B t ω + dB a m η * t := by
  have hεπ : ε < π := by linarith [pi_gt_two]
  have h := intervalIntegral.integral_mono_on t.coe_nonneg
    ((continuous_gDrift_gProc (m := m) (e := e) (x := x) hBc ha hε hεπ ω).abs.intervalIntegrable
      (μ := volume) 0 t)
    (((continuous_cut2_gProc (m := m) (e := e) (x := x) hBc ha hε hεπ η ω).add continuous_const
      ).intervalIntegrable (μ := volume) 0 t)
    fun r _ => abs_gDrift_le_cut2 ha hε hεη hη _
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add ((continuous_cut2_gProc hBc ha hε hεπ η ω).intervalIntegrable
    0 t) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [gJ]; linarith

theorem abs_gProc_le (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε) {η : ℝ}
    (hεη : ε ≤ η) (hη : η ≤ π / 2) (t : ℝ≥0) (ω : Ω) :
    |gProc a m ε e x B t ω| ≤ |x + B t ω * e| + gJ a m ε e x η B t ω + dB a m η * t := by
  have hεπ : ε < π := by linarith [pi_gt_two]
  rw [gProc_integralEq hBc ha hε hεπ ω t, smul_eq_mul]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun r : ℝ => gDrift a m ε (gProc a m ε e x B r.toNNReal ω)) t.coe_nonneg
  have h2 := integral_abs_gDrift_le (m := m) (e := e) (x := x) hBc ha hε hεη hη t ω
  have h3 := abs_add_le (x + B t ω * e) (∫ r in (0 : ℝ)..t,
    gDrift a m ε (gProc a m ε e x B r.toNNReal ω))
  rw [show x + (∫ r in (0 : ℝ)..t, gDrift a m ε (gProc a m ε e x B r.toNNReal ω)) + B t ω * e
    = (x + B t ω * e) + ∫ r in (0 : ℝ)..t, gDrift a m ε (gProc a m ε e x B r.toNNReal ω) by ring]
  linarith

/-- The crude bound `|U_t| ≤ |x + e B_t| + dB a m ε t`. -/
theorem abs_gProc_le_crude (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε)
    (hεπ : ε < π) (t : ℝ≥0) (ω : Ω) :
    |gProc a m ε e x B t ω| ≤ |x + B t ω * e| + dB a m ε * t := by
  rw [gProc_integralEq hBc ha hε hεπ ω t, smul_eq_mul]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
    (C := dB a m ε) (f := fun r : ℝ => gDrift a m ε (gProc a m ε e x B r.toNNReal ω))
    (fun r _ => norm_gDrift_le ha hε hεπ _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at h1
  have h3 := abs_add_le (x + B t ω * e) (∫ r in (0 : ℝ)..t,
    gDrift a m ε (gProc a m ε e x B r.toNNReal ω))
  rw [show x + (∫ r in (0 : ℝ)..t, gDrift a m ε (gProc a m ε e x B r.toNNReal ω)) + B t ω * e
    = (x + B t ω * e) + ∫ r in (0 : ℝ)..t, gDrift a m ε (gProc a m ε e x B r.toNNReal ω) by ring]
  linarith

theorem integrable_abs_add (hB : IsPreBrownianReal B P) (x e : ℝ) (t : ℝ≥0) :
    Integrable (fun ω => |x + B t ω * e|) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  exact ((integrable_const x).add ((hB.integrable_eval t).mul_const e)).abs

theorem integrable_abs_gProc (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) (t : ℝ≥0) :
    Integrable (fun ω => |gProc a m ε e x B t ω|) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine ((integrable_abs_add hB x e t).add (integrable_const (dB a m ε * t))).mono'
    (continuous_abs.measurable.comp (gProc_measurable' hBm hBc ha hε hεπ t)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_gProc_le_crude hBc ha hε hεπ t ω

/-! ### The Dynkin step -/

theorem abs_phi_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (y : ℝ) :
    |phi p ε y| ≤ |phi p ε 0| + 2 * testFunBound p ε * |y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (f := phi p ε)
    (C := 2 * testFunBound p ε) (fun z _ => (hasDerivAt_phi hε z).differentiableAt)
    (fun z _ => by
      rw [norm_deriv_eq_norm_fderiv]; exact (norm_derivs_phi_le hp0 hp1 hε z).1)
    convex_univ (mem_univ 0) (mem_univ y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  have := abs_sub_abs_le_abs_sub (phi p ε y) (phi p ε 0)
  linarith

theorem integrable_phi_gProc (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε) (hεπ : ε < π) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    Integrable (fun ω => phi p ε (gProc a m ε e x B t ω)) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hc : Continuous (phi p ε) := (contDiff_phi hε).continuous
  refine ((integrable_const |phi p ε 0|).add ((integrable_abs_gProc (m := m) (e := e) (x := x)
    hB hBm hBc ha hε hεπ t).const_mul (2 * testFunBound p ε))).mono'
    (hc.measurable.comp (gProc_measurable' hBm hBc ha hε hεπ t)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_phi_le hp0 hp1 hε _

/-- **Dynkin step.** `(p/24)(2η)^{p-1} E J_η ≤ E Φ(U_t) + C t`. -/
theorem dynkin_gJ_le (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpa : 32 * e ^ 2 * (1 - p) ≤ a) (hε : 0 < ε) (hεη : ε ≤ η)
    (hη : 2 * η ≤ lvl a m p) (t : ℝ≥0) :
    p / 24 * (2 * η) ^ (p - 1) * ∫ ω, gJ a m ε e x η B t ω ∂P
      ≤ (∫ ω, phi p ε (gProc a m ε e x B t ω) ∂P) + cgen a m e p * t := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hLπ := lvl_le_pi_div_two a m p
  have hεπ : ε < π := by linarith [pi_gt_two]
  have hM := QuantumZipper.Dynkin.dynkin_additive hB hBc (natFilt hBm) (natFilt_adapted hBm)
    (natFilt_le_past hBm) (lipschitzWith_gDrift (m := m) ha.le hε hεπ)
    (norm_gDrift_le ha.le hε hεπ) (gProc_integralEq (e := e) (x := x) hBc ha.le hε hεπ)
    (contDiff_phi (p := p) hε) (norm_derivs_phi_le hp0 hp1.le hε)
  set M := fun (t : ℝ≥0) ω => phi p ε (gProc a m ε e x B t ω) - phi p ε x
    - ∫ r in (0 : ℝ)..t, QuantumZipper.dynkinGen (gDrift a m ε) e (phi p ε)
        (gProc a m ε e x B r.toNNReal ω) with hMdef
  have hE : ∫ ω, M t ω ∂P = 0 := by
    have h := hM.setIntegral_eq (by simp : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h
    rw [← h]
    have h0 : M 0 =ᵐ[P] 0 := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
      have hU0 : gProc a m ε e x B 0 ω = x := by
        rw [gProc_integralEq hBc ha.le hε hεπ ω 0]
        simp [hω]
      simp [hMdef, hU0]
    rw [integral_congr_ae h0]
    simp
  set k := p / 24 * (2 * η) ^ (p - 1) with hk
  have hgc : ∀ ω, Continuous fun r : ℝ => QuantumZipper.dynkinGen (gDrift a m ε) e
      (phi p ε) (gProc a m ε e x B r.toNNReal ω) := fun ω =>
    (QuantumZipper.Dynkin.continuous_dynkinGen (contDiff_phi hε) (continuous_gDrift ha.le hε hεπ)
      e).comp ((continuous_gProc hBc ha.le hε hεπ ω).comp continuous_real_toNNReal)
  have hpt : ∀ ω, k * gJ a m ε e x η B t ω ≤
      phi p ε (gProc a m ε e x B t ω) + cgen a m e p * t - M t ω := by
    intro ω
    have hI : k * gJ a m ε e x η B t ω - cgen a m e p * t ≤
        ∫ r in (0 : ℝ)..t, QuantumZipper.dynkinGen (gDrift a m ε) e (phi p ε)
          (gProc a m ε e x B r.toNNReal ω) := by
      have hc1 := continuous_cut2_gProc (m := m) (e := e) (x := x) hBc ha.le hε hεπ η ω
      have h := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun r : ℝ => k * (cut2 η (gProc a m ε e x B r.toNNReal ω) *
          |gDrift a m ε (gProc a m ε e x B r.toNNReal ω)|) - cgen a m e p) t.coe_nonneg
        (((continuous_const.mul hc1).sub continuous_const).intervalIntegrable 0 t)
        ((hgc ω).intervalIntegrable 0 t)
        fun r _ => by
          show _ ≤ QuantumZipper.dynkinGen (gDrift a m ε) e (phi p ε) _
          rw [dynkinGen_phi_eq hε]
          exact le_gen ha hp0 hp1 hpa hε hεη hη _
      have e1 : ∫ r in (0 : ℝ)..t, (k * (cut2 η (gProc a m ε e x B r.toNNReal ω) *
          |gDrift a m ε (gProc a m ε e x B r.toNNReal ω)|) - cgen a m e p)
          = k * gJ a m ε e x η B t ω - cgen a m e p * t := by
        rw [intervalIntegral.integral_sub (f := fun r : ℝ => k * (cut2 η
          (gProc a m ε e x B r.toNNReal ω) * |gDrift a m ε (gProc a m ε e x B r.toNNReal ω)|))
          (g := fun _ => cgen a m e p) ((continuous_const.mul hc1).intervalIntegrable 0 t)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, gJ, mul_comm (t : ℝ)]
      rw [e1] at h
      exact h
    have hF0 : 0 ≤ phi p ε x := phi_nonneg hp0 hε hx
    simp only [hMdef]
    linarith
  have hint_l : Integrable (fun ω => k * gJ a m ε e x η B t ω) P :=
    (integrable_gJ hBm hBc ha.le hε hεπ η t).const_mul k
  have hA : Integrable (fun ω => phi p ε (gProc a m ε e x B t ω) + cgen a m e p * t) P :=
    (integrable_phi_gProc hB hBm hBc ha.le hε hεπ hp0 hp1.le t).add (integrable_const _)
  have hint_r : Integrable (fun ω => phi p ε (gProc a m ε e x B t ω) + cgen a m e p * t
      - M t ω) P := hA.sub (hM.integrable t)
  calc k * ∫ ω, gJ a m ε e x η B t ω ∂P = ∫ ω, k * gJ a m ε e x η B t ω ∂P :=
        (integral_const_mul k _).symm
    _ ≤ ∫ ω, (phi p ε (gProc a m ε e x B t ω) + cgen a m e p * t - M t ω) ∂P :=
        integral_mono hint_l hint_r hpt
    _ = (∫ ω, phi p ε (gProc a m ε e x B t ω) ∂P) + cgen a m e p * t := by
        rw [integral_sub hA (hM.integrable t), hE, sub_zero,
          integral_add (integrable_phi_gProc hB hBm hBc ha.le hε hεπ hp0 hp1.le t)
            (integrable_const _)]
        simp

/-! ### The bootstrap -/

/-- The exponent `p = 1 - min (1/2) (a / (32 e² + 1))`. -/
def gExp (a e : ℝ) : ℝ := 1 - min (1 / 2) (a / (32 * e ^ 2 + 1))

theorem gExp_pos (a e : ℝ) : 0 < gExp a e := by
  have := min_le_left (1 / 2 : ℝ) (a / (32 * e ^ 2 + 1)); unfold gExp; linarith

theorem gExp_lt_one (ha : 0 < a) : gExp a e < 1 := by
  have : 0 < min (1 / 2 : ℝ) (a / (32 * e ^ 2 + 1)) := lt_min (by norm_num) (by positivity)
  unfold gExp; linarith

theorem gExp_spec (ha : 0 < a) : 32 * e ^ 2 * (1 - gExp a e) ≤ a := by
  unfold gExp
  rw [sub_sub_cancel]
  have h1 := min_le_right (1 / 2 : ℝ) (a / (32 * e ^ 2 + 1))
  have h2 : 32 * e ^ 2 * (a / (32 * e ^ 2 + 1)) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg e]
  have h3 : 0 ≤ 32 * e ^ 2 := by positivity
  nlinarith

/-- The level `η₀`: `2 η₀ ≤ lvl` and `(p/24)(2η₀)^{p-1} ≥ 4`. -/
def gLvl (a m e : ℝ) : ℝ :=
  min (lvl a m (gExp a e) / 2) ((96 / gExp a e) ^ (1 / (gExp a e - 1)) / 2)

theorem gLvl_pos (ha : 0 < a) : 0 < gLvl a m e := by
  have := gExp_pos a e
  have := lvl_pos (m := m) (p := gExp a e) ha
  unfold gLvl
  exact lt_min (by positivity) (by positivity)

theorem two_gLvl_le (a m e : ℝ) : 2 * gLvl a m e ≤ lvl a m (gExp a e) := by
  have := min_le_left (lvl a m (gExp a e) / 2) ((96 / gExp a e) ^ (1 / (gExp a e - 1)) / 2)
  unfold gLvl; linarith

theorem gLvl_le_pi (a m e : ℝ) : gLvl a m e ≤ π / 4 := by
  have h1 := two_gLvl_le a m e
  have h2 := lvl_le_pi_div_two a m (gExp a e)
  linarith

theorem four_le_coeff (ha : 0 < a) {η : ℝ} (hη : 0 < η) (hηL : η ≤ gLvl a m e) :
    4 ≤ gExp a e / 24 * (2 * η) ^ (gExp a e - 1) := by
  set p := gExp a e
  have hp0 := gExp_pos a e
  have hp1 := gExp_lt_one (e := e) ha
  have hL : 2 * η ≤ (96 / p) ^ (1 / (p - 1)) := by
    have := min_le_right (lvl a m p / 2) ((96 / p) ^ (1 / (p - 1)) / 2)
    unfold gLvl at hηL; linarith
  have := Real.rpow_le_rpow_of_nonpos (by linarith) hL (by linarith : p - 1 ≤ 0)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p - 1 ≠ 0),
    Real.rpow_one] at this
  have h96 : p / 24 * (96 / p) = 4 := by
    rw [show p / 24 * (96 / p) = (p / p) * 4 by ring, div_self hp0.ne', one_mul]
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ p / 24)
  linarith

/-- The right-hand side `R(t)` of the occupation estimate. -/
def gR (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (a m e x : ℝ) (t : ℝ≥0) : ℝ :=
  2 + 2 * π + 2 * (∫ ω, |x + B t ω * e| ∂P) + 2 * dB a m (gLvl a m e) * t
    + cgen a m e (gExp a e) * t

/-- `E Φ(U_t) ≤ 2 + 2π + 2 E|x + e B_t| + 2 E J_η + 2 dB(η) t`. -/
theorem integral_phi_le (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (ha : 0 ≤ a) (hε : 0 < ε) {η : ℝ} (hεη : ε ≤ η)
    (hη : η ≤ π / 2) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    ∫ ω, phi p ε (gProc a m ε e x B t ω) ∂P
      ≤ 2 + 2 * π + 2 * (∫ ω, |x + B t ω * e| ∂P) + 2 * (∫ ω, gJ a m ε e x η B t ω ∂P)
        + 2 * dB a m η * t := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hεπ : ε < π := by linarith [pi_gt_two]
  have hJ := integrable_gJ (P := P) (m := m) (e := e) (x := x) hBm hBc ha hε hεπ η t
  have hX := integrable_abs_add hB x e t
  have hI1 : Integrable (fun ω => 2 + 2 * π + 2 * |x + B t ω * e|) P :=
    (integrable_const (2 + 2 * π)).add (hX.const_mul 2)
  have hI2 : Integrable (fun ω => 2 + 2 * π + 2 * |x + B t ω * e| + 2 * gJ a m ε e x η B t ω) P :=
    hI1.add (hJ.const_mul 2)
  have hI3 : Integrable (fun ω => 2 + 2 * π + 2 * |x + B t ω * e| + 2 * gJ a m ε e x η B t ω
      + 2 * dB a m η * t) P := hI2.add (integrable_const _)
  have h := integral_mono (integrable_phi_gProc (m := m) (e := e) (x := x) hB hBm hBc ha hε hεπ
      hp0 hp1 t) hI3
    (fun ω => by
      have h1 := phi_le hp0 hp1 hε (gProc a m ε e x B t ω)
      have h2 := abs_gProc_le (m := m) (e := e) (x := x) hBc ha hε hεη hη t ω
      show _ ≤ 2 + 2 * π + 2 * |x + B t ω * e| + 2 * gJ a m ε e x η B t ω + 2 * dB a m η * t
      linarith)
  have e1 : ∫ ω, (2 + 2 * π + 2 * |x + B t ω * e| + 2 * gJ a m ε e x η B t ω
      + 2 * dB a m η * t) ∂P = 2 + 2 * π + 2 * (∫ ω, |x + B t ω * e| ∂P)
        + 2 * (∫ ω, gJ a m ε e x η B t ω ∂P) + 2 * dB a m η * t := by
    rw [integral_add (f := fun ω => 2 + 2 * π + 2 * |x + B t ω * e| + 2 * gJ a m ε e x η B t ω)
      (g := fun _ => 2 * dB a m η * t) hI2 (integrable_const _),
      integral_add (f := fun ω => 2 + 2 * π + 2 * |x + B t ω * e|)
      (g := fun ω => 2 * gJ a m ε e x η B t ω) hI1 (hJ.const_mul 2),
      integral_add (f := fun _ => 2 + 2 * π) (g := fun ω => 2 * |x + B t ω * e|)
      (integrable_const _) (hX.const_mul 2), integral_const_mul, integral_const_mul]
    simp
  rw [e1] at h
  exact h

/-- **Occupation estimate.** For `ε ≤ η ≤ gLvl a m e` and `x ∈ [0, 2π]`,
`E J_η(t) ≤ (48/p) (2η)^{1-p} R(t)`. -/
theorem integral_gJ_le (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) (hε : 0 < ε) {η : ℝ}
    (hεη : ε ≤ η) (hη : η ≤ gLvl a m e) (t : ℝ≥0) :
    ∫ ω, gJ a m ε e x η B t ω ∂P
      ≤ 48 / gExp a e * (2 * η) ^ (1 - gExp a e) * gR P B a m e x t := by
  set p := gExp a e with hpdef
  set η0 := gLvl a m e
  have hp0 := gExp_pos a e
  have hp1 := gExp_lt_one (e := e) ha
  have hpa := gExp_spec (e := e) ha
  have hη0 : 0 < η := hε.trans_le hεη
  have hL0 := gLvl_pos (m := m) (e := e) ha
  have h2L := two_gLvl_le a m e
  have hLπ := gLvl_le_pi a m e
  have hpi := pi_gt_two
  have hJ0 : 0 ≤ ∫ ω, gJ a m ε e x η0 B t ω ∂P := integral_nonneg fun ω => gJ_nonneg η0 t ω
  have hJη : 0 ≤ ∫ ω, gJ a m ε e x η B t ω ∂P := integral_nonneg fun ω => gJ_nonneg η t ω
  -- the Dynkin step at `η₀` and at `η`
  have hD0 := dynkin_gJ_le (P := P) (m := m) (e := e) hB hBc hBm ha hx hp0 hp1 hpa hε
    (hεη.trans hη) h2L t
  have hD := dynkin_gJ_le (P := P) (m := m) (e := e) hB hBc hBm ha hx hp0 hp1 hpa hε hεη
    ((by linarith : 2 * η ≤ 2 * η0).trans h2L) t
  have hΦ := integral_phi_le (P := P) (m := m) (e := e) (x := x) hB hBm hBc ha.le hε
    (hεη.trans hη) (by linarith) hp0 hp1.le t
  have hc0 := four_le_coeff (m := m) (e := e) ha hL0 le_rfl
  have hc := four_le_coeff (m := m) (e := e) ha hη0 hη
  set R := gR P B a m e x t with hR
  have hRdef : R = 2 + 2 * π + 2 * (∫ ω, |x + B t ω * e| ∂P) + 2 * dB a m η0 * t
      + cgen a m e p * t := rfl
  -- `E J_{η₀} ≤ R / 2`
  have h4 : 4 * ∫ ω, gJ a m ε e x η0 B t ω ∂P ≤
      p / 24 * (2 * η0) ^ (p - 1) * ∫ ω, gJ a m ε e x η0 B t ω ∂P :=
    mul_le_mul_of_nonneg_right hc0 hJ0
  have hJ0R : 2 * ∫ ω, gJ a m ε e x η0 B t ω ∂P ≤ R := by linarith
  -- `κ (2η)^{p-1} E J_η ≤ 2 R`
  have hk : p / 24 * (2 * η) ^ (p - 1) * ∫ ω, gJ a m ε e x η B t ω ∂P ≤ 2 * R := by linarith
  have hpow : (2 * η) ^ (p - 1) * (2 * η) ^ (1 - p) = 1 := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hpos : 0 < (2 * η) ^ (1 - p) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : 48 / p * (2 * η) ^ (1 - p) * R
      = 24 / p * (2 * η) ^ (1 - p) * (2 * R) := by ring
  rw [h1]
  calc ∫ ω, gJ a m ε e x η B t ω ∂P
      = 24 / p * (2 * η) ^ (1 - p) * (p / 24 * (2 * η) ^ (p - 1) *
          ∫ ω, gJ a m ε e x η B t ω ∂P) := by
        have : 24 / p * (2 * η) ^ (1 - p) * (p / 24 * (2 * η) ^ (p - 1)) = 1 := by
          have hp' : p ≠ 0 := hp0.ne'
          calc 24 / p * (2 * η) ^ (1 - p) * (p / 24 * (2 * η) ^ (p - 1))
              = (24 / p * (p / 24)) * ((2 * η) ^ (p - 1) * (2 * η) ^ (1 - p)) := by ring
            _ = 1 := by rw [hpow]; field_simp
        rw [← mul_assoc, this, one_mul]
    _ ≤ 24 / p * (2 * η) ^ (1 - p) * (2 * R) := mul_le_mul_of_nonneg_left hk (by positivity)

end IGBlueprint.Lib.GapEst
