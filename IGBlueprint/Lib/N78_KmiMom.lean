import IGBlueprint.Lib.N78_KmnTxt
import IGBlueprint.Lib.N25_2Var
import IGBlueprint.Lib.N4_1Mk
import InteractingSLE.WangWu.NonBoundaryReconstruct

/-!
# Node 78.1, sub-part E0: second moments for `mean_integrable` and `mean_identity`

* `field_sq_le`: a test which is at most `B` and vanishes off a ball of radius `2 · 2⁻ⁿ` has second moment at most
  `A B² 16⁻ⁿ (n + 1)` under the field of the coupling, uniformly on bounded sets.
* `kernel_sq_le`: the second moment of the conditional mean given the curve is at most that of the field (Jensen).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Kmi

open IGBlueprint IGBlueprint.E3 InteractingSLE.WangWu

/-- The integral of a bounded function against a test in a small ball. -/
theorem abs_integral_mul_le {m : ℂ → ℝ} {C B r : ℝ} {c : ℂ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hm : ∀ z ∈ points hWin, |m z| ≤ C) (φ : Test hWin) (hB : ∀ z, |φ z| ≤ B)
    (hs : ∀ z, z ∉ ball c r → φ z = 0) : |∫ z, m z * φ z| ≤ C * B * (π * r ^ 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hgi : Integrable ((ball c r).indicator fun _ : ℂ => C * B) volume :=
    (integrableOn_const (measure_ball_lt_top (μ := volume)).ne).integrable_indicator measurableSet_ball
  have hpt : ∀ z, ‖m z * φ z‖ ≤ (ball c r).indicator (fun _ : ℂ => C * B) z := by
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : z ∈ ball c r
    · rw [indicator_of_mem hz]
      by_cases hzH : z ∈ points hWin
      · exact mul_le_mul (hm z hzH) (hB z) (abs_nonneg _) hC
      · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun ht => hzH (φ.tsupport_subset ht)
        rw [h0, abs_zero, mul_zero]
        positivity
    · rw [indicator_of_notMem hz, hs z hz, abs_zero, mul_zero]
  have h := norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)
  rw [integral_indicator_const _ measurableSet_ball, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [smul_eq_mul, measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp
  ring

/-- **Second moments of the field on small balls.** -/
theorem field_sq_le (k : ℝ) (w : Word) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (φ : Test hWin) (B : ℝ) (c : ℂ), ‖c‖ ≤ R → (∀ z, |φ z| ≤ B) →
      (∀ z, z ∉ ball c (2 / 2 ^ n) → φ z = 0) →
      MemLp (fun T : HField => T φ) 2 (w.field k) ∧
        ∫ T, (T φ) ^ 2 ∂w.field k ≤ A * B ^ 2 / 16 ^ n * (n + 1) := by
  obtain ⟨C, hC⟩ := (N4_1.mean_spec' k w).2.1
  have hC' : ∀ z ∈ points hWin, |w.mean k z| ≤ |C| := fun z hz => (hC z hz).trans (le_abs_self C)
  have hL : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  refine ⟨16 * π ^ 2 * (Real.log (R + 2) + 9 + |C| ^ 2), by positivity, fun n φ B c hc hB hs => ?_⟩
  obtain ⟨h1, h2⟩ := N25_2.proper_sq N4_1.hWin_adm' (N4_1.locInt_mean' k w) φ
  refine ⟨h1, ?_⟩
  have h2p : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 / 2 ^ n := ⟨_, rfl⟩
  rw [← hr] at hs
  have hr0 : 0 < r := by rw [hr]; positivity
  have h3 := zeroGFFTestCov_self_le_of_ball φ hr0 hB hs
  have h4 := abs_integral_mul_le (abs_nonneg C) hr0.le hC' φ hB hs
  have h5 : (∫ z, w.mean k z * φ z) ^ 2 ≤ (|C| * B * (π * r ^ 2)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have hr4 : r ^ 4 = 16 / 16 ^ n := by
    rw [hr, div_pow, ← pow_mul, mul_comm n 4, pow_mul]
    norm_num
  have hlog : Real.log ((‖c‖ + r) / r) ≤ Real.log (R + 2) + n := by
    have hn1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hle : (‖c‖ + r) / r ≤ (R + 2) * 2 ^ n := by
      rw [div_le_iff₀ hr0, hr]
      field_simp
      nlinarith
    calc Real.log ((‖c‖ + r) / r) ≤ Real.log ((R + 2) * 2 ^ n) := Real.log_le_log (by positivity) hle
      _ = Real.log (R + 2) + n * Real.log 2 := by
          rw [Real.log_mul (by positivity) h2p.ne', Real.log_pow]
      _ ≤ Real.log (R + 2) + n := by
          have := Real.log_two_lt_d9
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∫ T, (T φ) ^ 2 ∂w.field k
      = QuantumZipper.zeroGFFTestCov hWin φ φ + (∫ z, w.mean k z * φ z) ^ 2 := h2
    _ ≤ B ^ 2 * (π * r ^ 2) * (π * r ^ 2 * Real.log ((‖c‖ + r) / r) + 8 * π * r ^ 2) +
          (|C| * B * (π * r ^ 2)) ^ 2 := add_le_add h3 h5
    _ = π ^ 2 * B ^ 2 * r ^ 4 * (Real.log ((‖c‖ + r) / r) + 8 + |C| ^ 2) := by ring
    _ ≤ π ^ 2 * B ^ 2 * r ^ 4 * ((Real.log (R + 2) + 9 + |C| ^ 2) * (n + 1)) := by
        gcongr
        nlinarith [mul_nonneg hL hn0, mul_nonneg (sq_nonneg |C|) hn0]
    _ = _ := by rw [hr4]; ring

/-- Jensen for the square. -/
theorem enorm_integral_sq_le {X : Type*} [MeasurableSpace X] (κ : Measure X) [IsProbabilityMeasure κ] {f : X → ℝ}
    (hf : AEStronglyMeasurable f κ) : ‖∫ x, f x ∂κ‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂κ := by
  have h1 : ‖∫ x, f x ∂κ‖ₑ ≤ eLpNorm f 2 κ := by
    refine (enorm_integral_le_lintegral_enorm f).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hf
  refine (pow_le_pow_left' h1 2).trans (le_of_eq ?_)
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := κ) (p := 2) (by norm_num)
  simpa using h2

/-- **The conditional mean given the curve has the second moment of the field at most**, and almost every kernel
integrates the test. -/
theorem kernel_sq_le {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ] {φ : Test hWin}
    (hφ : MemLp (fun T : HField => T φ) 2 (μ.map Prod.snd)) :
    (∀ᵐ c ∂μ.map Prod.fst, Integrable (fun T : HField => T φ) (μ.condKernel c)) ∧
      ∫⁻ c, ‖∫ T, T φ ∂μ.condKernel c‖ₑ ^ 2 ∂μ.map Prod.fst ≤
        ENNReal.ofReal (∫ T, (T φ) ^ 2 ∂μ.map Prod.snd) := by
  have hm : Measurable fun T : HField => T φ := LQGMetric.measurable_distOn_apply φ
  have hm2 : Measurable fun T : HField => ‖T φ‖ₑ ^ 2 := hm.enorm.pow_const 2
  have hdis : μ.map Prod.fst ⊗ₘ μ.condKernel = μ := μ.disintegrate μ.condKernel
  have e : ∫⁻ c, ∫⁻ T, ‖T φ‖ₑ ^ 2 ∂μ.condKernel c ∂μ.map Prod.fst = ENNReal.ofReal (∫ T, (T φ) ^ 2 ∂μ.map Prod.snd) := by
    have h1 := Measure.lintegral_compProd (μ := μ.map Prod.fst) (κ := μ.condKernel)
      (f := fun p : Curve × HField => ‖p.2 φ‖ₑ ^ 2) (hm2.comp measurable_snd)
    rw [hdis] at h1
    rw [← h1, ofReal_integral_eq_lintegral_ofReal hφ.integrable_sq (Eventually.of_forall fun T => sq_nonneg _),
      lintegral_map (hm.pow_const 2).ennreal_ofReal measurable_snd]
    refine lintegral_congr fun p => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  constructor
  · have hfin : ∀ᵐ c ∂μ.map Prod.fst, ∫⁻ T, ‖T φ‖ₑ ^ 2 ∂μ.condKernel c < ⊤ :=
      ae_lt_top hm2.lintegral_kernel (by rw [e]; exact ENNReal.ofReal_ne_top)
    filter_upwards [hfin] with c hc
    have : MemLp (fun T : HField => T φ) 2 (μ.condKernel c) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := fun T : HField => T φ) (μ := μ.condKernel c) (p := 2)
        (by norm_num)
      simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h2
      rw [← h2] at hc
      by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h] at hc
      simp at hc
    exact this.integrable (by norm_num)
  · rw [← e]
    exact lintegral_mono fun c => enorm_integral_sq_le _ hm.aestronglyMeasurable

end IGBlueprint.Lib.N78_Kmi
