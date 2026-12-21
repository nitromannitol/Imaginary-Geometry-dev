import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
noncomputable section
open MeasureTheory Real Complex
open scoped SchwartzMap FourierTransform ComplexInnerProductSpace
open LineDeriv
namespace IGBlueprint.Lib.N59_2

/-- Fourier multipliers for all iterated directional derivatives of a test. -/
theorem fourier_iterated_line {n : ℕ} (m : Fin n → ℂ) (f : 𝓢(ℂ,ℂ)) (ξ : ℂ) :
    (𝓕 (∂^{m} f) : 𝓢(ℂ,ℂ)) ξ =
      (∏ j : Fin n, (2*(Real.pi:ℂ)*I)*((inner ℝ ξ (m j):ℝ):ℂ))*(𝓕 f : 𝓢(ℂ,ℂ)) ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left,SchwartzMap.fourier_lineDerivOp_eq,Fin.prod_univ_succ]
    have htemp : (inner ℝ · (m 0)).HasTemperateGrowth := ((innerSL ℝ).flip (m 0)).hasTemperateGrowth
    simp only [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply htemp,Complex.real_smul,smul_eq_mul]
    rw [ih (Fin.tail m)]
    simp only [Fin.tail]
    ring

/-- Plancherel turns the directional derivative bound into an explicit polynomial weight. -/
theorem iterated_line_L2 {n : ℕ} (m : Fin n → ℂ) (f : 𝓢(ℂ,ℂ)) :
    (∫ z : ℂ, ‖∂^{m} f z‖^2) =
      ∫ ξ : ℂ, (∏ j : Fin n, ((2*Real.pi)^2*(inner ℝ ξ (m j))^2)) * ‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier (∂^{m} f)]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change ‖(𝓕 (∂^{m} f) : 𝓢(ℂ,ℂ)) ξ‖^2 = _
    rw [fourier_iterated_line,norm_mul,mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

/-- A cubic Fourier weight controls every directional derivative of order
at most three, uniformly for unit directions. -/
theorem iterated_line_le_H3 {n : ℕ} (hn : n≤3) (m : Fin n → ℂ) (hm : ∀ j, ‖m j‖≤1)
    (f : 𝓢(ℂ,ℂ))
    (hInt : Integrable (fun ξ : ℂ => (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2)) :
    (∫ z : ℂ, ‖∂^{m} f z‖^2) ≤ (2*Real.pi)^6*
      ∫ ξ : ℂ, (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := by
  rw [iterated_line_L2,←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity)
    (hInt.const_mul _) (ae_of_all _ fun ξ => ?_)
  have hprod : (∏ j : Fin n, (2*Real.pi)^2*(inner ℝ ξ (m j))^2) ≤
      ((2*Real.pi)^2*(1+‖ξ‖^2))^n := by
    calc _ ≤ ∏ _j : Fin n, (2*Real.pi)^2*(1+‖ξ‖^2) := ?_
         _ = _ := by simp
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : |inner ℝ ξ (m j)|≤‖ξ‖ :=
      (abs_real_inner_le_norm ξ (m j)).trans (mul_le_of_le_one_right (norm_nonneg _) (hm j))
    have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 he
    rw [sq_abs] at h
    linarith
  have hbase : 1≤(2*Real.pi)^2*(1+‖ξ‖^2) := by
    apply one_le_mul_of_one_le_of_one_le
    · nlinarith [Real.pi_gt_three]
    · linarith [sq_nonneg ‖ξ‖]
  have h' := hprod.trans (pow_le_pow_right₀ hbase hn)
  have h'' : (∏ j : Fin n, (2*Real.pi)^2*(inner ℝ ξ (m j))^2) ≤
      (2*Real.pi)^6*(1+‖ξ‖^2)^3 := by
    simpa only [mul_pow,←pow_mul] using h'
  convert mul_le_mul_of_nonneg_right h'' (sq_nonneg ‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖) using 1 <;> try ring

end IGBlueprint.Lib.N59_2
