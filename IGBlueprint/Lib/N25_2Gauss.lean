import IGBlueprint.Lib.N25_2
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Node 25.2: a shifted standard normal

The step "replacing `H` by `H(0)` costs this order in variation since a single standard normal
shifts by that norm and its density has integrable derivative" (IG.tex 10393-10396):
`tv (N(0,1)) (N(a,1)) ≤ M |a|` with `M = E|Z|` (`tv_gaussian_shift`). The density difference is
the integral over `[0,a]` of the derivative in the mean, and Tonelli moves the integral in `x`
inside.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Interval

namespace IGBlueprint.Lib.N25_2

open IGBlueprint

/-- The density of `N(t,1)` at `x`. -/
def q (t x : ℝ) : ℝ := gaussianPDFReal t 1 x

theorem q_eq (t x : ℝ) : q t x = (√(2 * π))⁻¹ * rexp (-(1/2) * (x - t) ^ 2) := by
  simp only [q, gaussianPDFReal, NNReal.coe_one, mul_one]
  congr 2
  ring

theorem q_nonneg (t x : ℝ) : 0 ≤ q t x := gaussianPDFReal_nonneg _ _ _

theorem continuous_q : Continuous fun p : ℝ × ℝ => q p.1 p.2 := by
  simp only [q_eq]
  fun_prop

theorem hasDerivAt_q (x t : ℝ) : HasDerivAt (fun s => q s x) ((x - t) * q t x) t := by
  have h0 := (hasDerivAt_id' t).const_sub x
  have h1 : HasDerivAt (fun s : ℝ => -(1/2) * (x - s) ^ 2) (x - t) t := by
    have h := ((h0.mul h0).const_mul (-(1/2 : ℝ))).congr_deriv
      (show -(1/2 : ℝ) * (-1 * (x - t) + (x - t) * -1) = x - t by ring)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.mul_apply]
    ring
  have h2 := h1.exp.const_mul ((√(2 * π))⁻¹)
  have e : (fun s => q s x) = fun s => (√(2 * π))⁻¹ * rexp (-(1/2) * (x - s) ^ 2) :=
    funext fun s => q_eq s x
  rw [e]
  exact h2.congr_deriv (by rw [q_eq]; ring)

theorem continuous_dq (x : ℝ) : Continuous fun t => (x - t) * q t x :=
  (continuous_const.sub continuous_id).mul (continuous_q.comp (continuous_id.prodMk continuous_const))

theorem q_sub (x a : ℝ) : q a x - q 0 x = ∫ t in (0 : ℝ)..a, (x - t) * q t x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_q x t)
    ((continuous_dq x).intervalIntegrable 0 a)).symm

theorem abs_q_sub (x a : ℝ) : |q a x - q 0 x| ≤ ∫ t in Ι (0 : ℝ) a, |x - t| * q t x := by
  rw [q_sub]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun t => (x - t) * q t x)
    (μ := volume) (a := 0) (b := a)).trans (le_of_eq ?_)
  congr 1
  funext t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q_nonneg t x)]

/-- `E|Z|` for a standard normal `Z`. -/
def M : ℝ := ∫ y, |y| * q 0 y

theorem integrable_abs_q : Integrable fun y => |y| * q 0 y := by
  have := ((integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).abs).const_mul
    ((√(2 * π))⁻¹)
  refine this.congr (ae_of_all _ fun y => ?_)
  simp only [q_eq, sub_zero]
  rw [abs_mul, abs_of_pos (exp_pos _)]
  ring

theorem M_nonneg : 0 ≤ M := integral_nonneg fun y => mul_nonneg (abs_nonneg y) (q_nonneg 0 y)

theorem q_shift (t x : ℝ) : q t x = q 0 (x - t) := by
  rw [q_eq, q_eq, sub_zero]

theorem integral_shift (t : ℝ) : ∫ x, |x - t| * q t x = M := by
  have e : (fun x => |x - t| * q t x) = fun x => (fun y => |y| * q 0 y) (x - t) :=
    funext fun x => by rw [q_shift]
  rw [e, integral_sub_right_eq_self (fun y => |y| * q 0 y) t]
  rfl

theorem integrable_shift (t : ℝ) : Integrable fun x => |x - t| * q t x := by
  have e : (fun x => |x - t| * q t x) = fun x => (fun y => |y| * q 0 y) (x - t) :=
    funext fun x => by rw [q_shift]
  rw [e]
  exact integrable_abs_q.comp_sub_right t

/-- `∫ |q_a - q_0| ≤ M |a|`. -/
theorem integral_abs_q_sub (a : ℝ) : ∫ x, |q a x - q 0 x| ≤ M * |a| := by
  have : IsFiniteMeasure (volume.restrict (Ι (0 : ℝ) a)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × ℝ → ℝ := fun p => |p.1 - p.2| * q p.2 p.1
  have hFc : Continuous F :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).mul
      (continuous_q.comp (continuous_snd.prodMk continuous_fst))
  have hint : Integrable F (volume.prod (volume.restrict (Ι (0 : ℝ) a))) := by
    rw [integrable_prod_iff' hFc.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => integrable_shift t, ?_⟩
    have e : (fun t => ∫ x, ‖F (x, t)‖) = fun _ => M := funext fun t => by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (q_nonneg _ _)]
      exact integral_shift t
    rw [e]
    exact integrable_const M
  have h1 : ∫ x, |q a x - q 0 x| ≤ ∫ x, ∫ t in Ι (0 : ℝ) a, |x - t| * q t x :=
    integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hint.integral_prod_left
      (ae_of_all _ fun x => abs_q_sub x a)
  have h2 : ∫ x, ∫ t in Ι (0 : ℝ) a, |x - t| * q t x =
      ∫ t in Ι (0 : ℝ) a, ∫ x, |x - t| * q t x :=
    integral_integral_swap (f := fun x t => |x - t| * q t x) hint
  rw [h2] at h1
  have h3 : ∫ t in Ι (0 : ℝ) a, ∫ x, |x - t| * q t x = M * |a| := by
    simp only [integral_shift]
    rw [setIntegral_const, Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _),
      sub_zero, smul_eq_mul, mul_comm]
  linarith

theorem gaussian_apply_toReal (t : ℝ) (A : Set ℝ) :
    (gaussianReal t 1 A).toReal = ∫ x in A, q t x := by
  rw [gaussianReal_apply_eq_integral t one_ne_zero A]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)

/-- **Shifting a standard normal by `a` costs at most `E|Z| |a|` in total variation.** -/
theorem tv_gaussian_shift (a : ℝ) : tv (gaussianReal 0 1) (gaussianReal a 1) ≤ M * |a| := by
  refine tv_le fun A hA => ?_
  rw [gaussian_apply_toReal, gaussian_apply_toReal]
  have hi : ∀ t, Integrable (fun x => q t x) := fun t => integrable_gaussianPDFReal t 1
  rw [← integral_sub (hi 0).integrableOn (hi a).integrableOn]
  calc |∫ x in A, (q 0 x - q a x)| ≤ ∫ x in A, |q 0 x - q a x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, |q 0 x - q a x| :=
        setIntegral_le_integral ((hi 0).sub (hi a)).abs (ae_of_all _ fun x => abs_nonneg _)
    _ = ∫ x, |q a x - q 0 x| := by simp only [abs_sub_comm]
    _ ≤ M * |a| := integral_abs_q_sub a

end IGBlueprint.Lib.N25_2
