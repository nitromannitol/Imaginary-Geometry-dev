import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Local holomorphic primitives for the Green potential. The bound on the pole
parameter is required only where the density is nonzero. This covers both an ordinary
real center and the coordinate at infinity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N37_3Cy

def logIntegral (ρ : ℂ → ℝ) (p : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ y, (ρ y : ℂ) * log (1 + z * p y)

structure LogData (ρ : ℂ → ℝ) (p : ℂ → ℂ) (B : ℝ) : Prop where
  hm : Measurable ρ
  hi : Integrable ρ
  hp : Measurable p
  hb : 0 < B
  bound : ∀ y, ρ y ≠ 0 → ‖p y‖ ≤ B

namespace LogData

variable {ρ : ℂ → ℝ} {p : ℂ → ℂ} {B : ℝ} (h : LogData ρ p B)

include h

theorem conjugate : LogData ρ (fun y => conj (p y)) B :=
  ⟨h.hm, h.hi, Complex.continuous_conj.measurable.comp h.hp, h.hb,
    fun y hy => by rw [norm_conj]; exact h.bound y hy⟩

theorem small {z : ℂ} (hz : ‖z‖ * B < 1 / 2) {y : ℂ} (hy : ρ y ≠ 0) :
    ‖z * p y‖ < 1 / 2 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.bound y hy) (norm_nonneg _)) hz

theorem log_bound {z : ℂ} (hz : ‖z‖ * B < 1 / 2) (y : ℂ) :
    ‖(ρ y : ℂ) * log (1 + z * p y)‖ ≤ |ρ y| * (2 * B * ‖z‖) := by
  by_cases hy : ρ y = 0
  · simp [hy]
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_log_one_add_half_le_self (h.small hz hy).le).trans ?_)
    (abs_nonneg _)
  rw [norm_mul]
  calc
    _ ≤ 2 * (‖z‖ * B) := mul_le_mul (by norm_num)
      (mul_le_mul_of_nonneg_left (h.bound y hy) (norm_nonneg _)) (by positivity) (by norm_num)
    _ = _ := by ring

theorem log_meas (z : ℂ) :
    Measurable fun y => (ρ y : ℂ) * log (1 + z * p y) :=
  (Complex.continuous_ofReal.measurable.comp h.hm).mul
    (Complex.measurable_log.comp (measurable_const.add (measurable_const.mul h.hp)))

theorem log_int {z : ℂ} (hz : ‖z‖ * B < 1 / 2) :
    Integrable fun y => (ρ y : ℂ) * log (1 + z * p y) :=
  (h.hi.abs.mul_const (2 * B * ‖z‖)).mono' (h.log_meas z).aestronglyMeasurable
    (Eventually.of_forall (h.log_bound hz))

theorem log_norm {z : ℂ} (hz : ‖z‖ * B < 1 / 2) :
    ‖logIntegral ρ p z‖ ≤ (∫ y, |ρ y|) * (2 * B * ‖z‖) := by
  unfold logIntegral
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  exact integral_mono (h.log_int hz).norm (h.hi.abs.mul_const _) (h.log_bound hz)

theorem log_diff {z : ℂ} (hz : ‖z‖ * B < 1 / 2) : DifferentiableAt ℂ (logIntegral ρ p) z := by
  let D := fun (w y : ℂ) => (ρ y : ℂ) * (p y / (1 + w * p y))
  let U := {w : ℂ | ‖w‖ * B < 1 / 2}
  have hU : U ∈ 𝓝 z := (isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds hz
  have hD : Measurable (D z) := (Complex.continuous_ofReal.measurable.comp h.hm).mul
    (h.hp.div (measurable_const.add (measurable_const.mul h.hp)))
  have hb : ∀ y, ∀ w ∈ U, ‖D w y‖ ≤ |ρ y| * (2 * B) := by
    intro y w hw
    by_cases hy : ρ y = 0
    · simp [D, hy]
    have ht := h.small (z := w) hw hy
    have hn : 1 / 2 < ‖1 + w * p y‖ := by
      have h1 := norm_sub_le (1 + w * p y) (w * p y)
      rw [add_sub_cancel_right, norm_one] at h1
      linarith
    simp only [D, norm_mul, norm_real, Real.norm_eq_abs, norm_div]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0 < ‖1 + w * p y‖)).2 ?_)
      (abs_nonneg _)
    have := h.hb
    nlinarith [h.bound y hy]
  have hd : ∀ y, ∀ w ∈ U, HasDerivAt (fun u => (ρ y : ℂ) * log (1 + u * p y)) (D w y) w := by
    intro y w hw
    by_cases hy : ρ y = 0
    · simpa [D, hy] using hasDerivAt_const w (0 : ℂ)
    have hl := mem_slitPlane_of_norm_lt_one ((h.small (z := w) hw hy).trans (by norm_num))
    simpa only [one_mul, D] using
      ((((hasDerivAt_id' w).mul_const (p y)).const_add (1 : ℂ)).clog hl).const_mul (ρ y : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => (ρ y : ℂ) * log (1 + u * p y)) (F' := D)
    (bound := fun y => |ρ y| * (2 * B)) hU
    (Eventually.of_forall fun u => (h.log_meas u).aestronglyMeasurable) (h.log_int hz)
    hD.aestronglyMeasurable (Eventually.of_forall hb) (h.hi.abs.mul_const _) (Eventually.of_forall hd)
    ).2.differentiableAt

end LogData

def primitive (ρ : ℂ → ℝ) (p : ℂ → ℂ) (z : ℂ) : ℂ :=
  I * (logIntegral ρ (fun y => conj (p y)) z - logIntegral ρ p z)

namespace LogData

variable {ρ : ℂ → ℝ} {p : ℂ → ℂ} {B : ℝ} (h : LogData ρ p B)

include h

theorem prim_diff {z : ℂ} (hz : ‖z‖ * B < 1 / 2) : DifferentiableAt ℂ (primitive ρ p) z :=
  ((h.conjugate.log_diff hz).sub (h.log_diff hz)).const_mul I

theorem prim_im {z : ℂ} (hz : ‖z‖ * B < 1 / 2) :
    (primitive ρ p z).im =
      ∫ y, ρ y * (Real.log ‖1 + z * conj (p y)‖ - Real.log ‖1 + z * p y‖) := by
  rw [primitive, I_mul_im, logIntegral, logIntegral, ← integral_sub (h.conjugate.log_int hz) (h.log_int hz)]
  refine (integral_re ((h.conjugate.log_int hz).sub (h.log_int hz))).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ((ρ y : ℂ) * log (1 + z * conj (p y)) - (ρ y : ℂ) * log (1 + z * p y)).re = _
  simp only [sub_re, re_ofReal_mul, log_re, mul_sub]

theorem prim_odd {z : ℂ} (hz : ‖z‖ * B < 1 / 2) :
    (primitive ρ p (conj z)).im = -(primitive ρ p z).im := by
  rw [h.prim_im (z := conj z) (by rwa [norm_conj]), h.prim_im hz, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e (u : ℂ) : ‖1 + conj z * conj u‖ = ‖1 + z * u‖ := by
    simpa only [map_add,map_one,map_mul] using norm_conj (1 + z*u)
  dsimp only
  rw [e, show ‖1 + conj z * p y‖ = ‖1 + z * conj (p y)‖ by
    simpa only [starRingEnd_self_apply] using e (conj (p y))]
  ring

end LogData

end IGBlueprint.Lib.N37_3Cy
