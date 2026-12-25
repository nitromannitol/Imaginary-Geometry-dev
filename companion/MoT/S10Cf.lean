import Mathlib

/-!
# S10, comparison, part f: three small facts on Gaussian exponentials and averages
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exponential moments of a centered Gaussian. -/
theorem gexp {Z : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hZ : HasLaw Z (gaussianReal 0 v.toNNReal) P) (c b : ℝ) :
    Integrable (fun ω => Real.exp (c + b * Z ω)) P ∧
      ∫ ω, Real.exp (c + b * Z ω) ∂P = Real.exp (c + b ^ 2 * v / 2) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (b * x)) (gaussianReal 0 v.toNNReal) :=
    integrable_exp_mul_gaussianReal b
  have h2 : ∫ x, Real.exp (b * x) ∂gaussianReal 0 v.toNNReal = Real.exp (v * b ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v.toNNReal)) b
    simp only [mgf, id] at h
    rw [h, Real.coe_toNNReal _ hv, zero_mul, zero_add]
  have i1 : Integrable (fun ω => Real.exp (b * Z ω)) P := hZ.integrable_fun_comp h1
  have e1 : ∫ ω, Real.exp (b * Z ω) ∂P = Real.exp (v * b ^ 2 / 2) := by
    rw [← h2]
    exact hZ.integral_comp (f := fun x => Real.exp (b * x)) (by fun_prop)
  simp_rw [Real.exp_add]
  refine ⟨i1.const_mul _, ?_⟩
  rw [integral_const_mul, e1]
  congr 2; ring

/-- A mean of absolute values from a second moment. -/
theorem mean_abs_le {Z : Ω → ℝ} [IsProbabilityMeasure P] (h1 : Integrable Z P)
    (h2 : Integrable (fun ω => Z ω ^ 2) P)
    {B : ℝ} (hB : 0 < B) (h : ∫ ω, Z ω ^ 2 ∂P ≤ B ^ 2) : ∫ ω, |Z ω| ∂P ≤ B := by
  have hp : ∀ ω, |Z ω| ≤ B / 2 + (2 * B)⁻¹ * Z ω ^ 2 := by
    intro ω
    have h3 : 0 ≤ (|Z ω| - B) ^ 2 := sq_nonneg _
    have h4 : |Z ω| ^ 2 = Z ω ^ 2 := sq_abs _
    have e : B / 2 + (2 * B)⁻¹ * Z ω ^ 2 = (B ^ 2 + Z ω ^ 2) / (2 * B) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  calc ∫ ω, |Z ω| ∂P ≤ ∫ ω, (B / 2 + (2 * B)⁻¹ * Z ω ^ 2) ∂P :=
        integral_mono h1.abs ((integrable_const _).add (h2.const_mul _)) hp
    _ = B / 2 + (2 * B)⁻¹ * ∫ ω, Z ω ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (h2.const_mul _), integral_const_mul]; simp
    _ ≤ B / 2 + (2 * B)⁻¹ * B ^ 2 := by gcongr
    _ = B := by field_simp; ring

/-- Joint integrability of `f(t) e^{c + b Z_t}`. -/
theorem int_exp [IsProbabilityMeasure P] {S : Set ℝ} (hS : MeasurableSet S) (hSf : volume S < ⊤)
    {Z : ℝ → Ω → ℝ} (hZ : Measurable fun p : ℝ × Ω => Z p.1 p.2) {v : ℝ} (hv : 0 ≤ v)
    (hl : ∀ t ∈ S, HasLaw (Z t) (gaussianReal 0 v.toNNReal) P) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ t, |f t| ≤ M) (c b : ℝ) :
    Integrable (fun p : Ω × ℝ => f p.2 * Real.exp (c + b * Z p.2 p.1)) (P.prod (volume.restrict S)) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf.ne
  have hm : Measurable fun p : Ω × ℝ => f p.2 * Real.exp (c + b * Z p.2 p.1) :=
    (hf.comp measurable_snd).mul ((measurable_const.add ((hZ.comp measurable_swap).const_mul b)).exp)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨(ae_restrict_iff' hS).2 (ae_of_all _ fun t ht => ((gexp hv (hl t ht) c b).1.const_mul (f t))), ?_⟩
  refine Integrable.mono' (integrable_const (M * Real.exp (c + b ^ 2 * v / 2)))
    hm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    ((ae_restrict_iff' hS).2 (ae_of_all _ fun t ht => ?_))
  have e : ∀ ω, ‖f t * Real.exp (c + b * Z t ω)‖ = |f t| * Real.exp (c + b * Z t ω) := fun ω => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  simp_rw [e]
  rw [integral_const_mul, (gexp hv (hl t ht) c b).2, Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (hM t) (Real.exp_pos _).le

/-- `E|∫_S H| ≤ B |S|` if `E|H_t| ≤ B` for `t ∈ S`. -/
theorem mean_int_le [IsProbabilityMeasure P] {S : Set ℝ} (hS : MeasurableSet S) (hSf : volume S < ⊤)
    {H : Ω × ℝ → ℝ} (hH : Integrable H (P.prod (volume.restrict S))) {B : ℝ}
    (hB : ∀ t ∈ S, ∫ ω, |H (ω, t)| ∂P ≤ B) : ∫ ω, |∫ t in S, H (ω, t)| ∂P ≤ B * volume.real S := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf.ne
  calc ∫ ω, |∫ t in S, H (ω, t)| ∂P ≤ ∫ ω, (∫ t in S, |H (ω, t)|) ∂P := by
        refine integral_mono hH.integral_prod_left.abs hH.abs.integral_prod_left fun ω => ?_
        exact abs_integral_le_integral_abs
    _ = ∫ t in S, ∫ ω, |H (ω, t)| ∂P := integral_integral_swap (f := fun ω t => |H (ω, t)|) hH.abs
    _ ≤ ∫ _ in S, B := by
        refine setIntegral_mono_on (hH.abs.integral_prod_right) (integrable_const _) hS hB
    _ = B * volume.real S := by simp [mul_comm]

end MoT.S10
