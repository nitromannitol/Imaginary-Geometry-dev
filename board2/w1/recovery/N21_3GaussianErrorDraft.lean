import IGBlueprint.Lib.N21_3Global
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem gaussian_abs_moment_scaled (d : ℝ) (hd : 0 ≤ d) (k : ℕ) :
    (∫ y,|y|^k∂gaussianReal 0 d.toNNReal) =
      (Real.sqrt d)^k * ∫ y,|y|^k∂gaussianReal 0 1 := by
  have hm : (gaussianReal 0 1).map (fun x=>Real.sqrt d*x)=gaussianReal 0 d.toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt hd,Real.coe_toNNReal _ hd]
  have hf : Measurable (fun x : ℝ=>Real.sqrt d*x) := measurable_const.mul measurable_id
  rw [← hm,integral_map hf.aemeasurable
    (show AEStronglyMeasurable (fun y : ℝ=>|y|^k) ((gaussianReal 0 1).map (fun x=>Real.sqrt d*x)) from (continuous_abs.pow k).aestronglyMeasurable)]
  simp_rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg d),mul_pow,integral_const_mul]

theorem gaussian_abs_moment_integrable (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ=>|y|^k) (gaussianReal 0 v) := by
  by_cases hk : k=0
  · simp [hk]
  have h := memLp_id_gaussianReal (μ:=0) (v:=v) (k:ℝ≥0)
  have h' := h.integrable_norm_pow hk
  simpa [Real.norm_eq_abs] using h'

theorem brownian_increment_abs_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω→ℝ} (hX : Measurable X) {d : ℝ} (hd : 0≤d)
    (hG : P.map X=gaussianReal 0 d.toNNReal) (k : ℕ) :
    Integrable (fun x=>|X x|^k) P ∧
    (∫ x,|X x|^k∂P)=(Real.sqrt d)^k * ∫ y,|y|^k∂gaussianReal 0 1 := by
  have hI := gaussian_abs_moment_integrable d.toNNReal k
  rw [← hG] at hI
  refine ⟨(integrable_map_measure (continuous_abs.pow k).aestronglyMeasurable hX.aemeasurable).1 hI,?_⟩
  have hF : Continuous (fun y : ℝ=>|y|^k) := continuous_abs.pow k
  rw [← integral_map hX.aemeasurable hF.aestronglyMeasurable,hG,gaussian_abs_moment_scaled d hd]

theorem abs_sin_div_sub_le (w x : ℝ) (hw : w≠0) :
    |Real.sin (w*x)/w-x|≤w^2*|x|^3/6 := by
  have h := Real.abs_sub_sin_le (w*x)
  rw [abs_mul,mul_pow] at h
  rw [show Real.sin (w*x)/w-x=(Real.sin (w*x)-w*x)/w by field_simp,abs_div,abs_sub_comm]
  apply (div_le_iff₀ (abs_pos.2 hw)).2
  refine h.trans_eq ?_
  rw [← sq_abs w]
  ring

theorem abs_cos_sub_one_le (w x : ℝ) :
    |Real.cos (w*x)-1|≤|w| * |x| := by
  simpa [abs_mul] using Real.abs_cos_sub_cos_le (w*x) 0

end IGBlueprint.Lib.N21_3
