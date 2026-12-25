import MoT.S03A10AA

/-!
# A10a, part E: the second moment of an integral over a disk (abstract)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S03A10A

theorem half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem lint_le {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ x, f x ∂ν ≤ (∫⁻ x, f x ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (ν univ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf (g := fun _ => 1) aemeasurable_const
  simpa using h

theorem lint_sq {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ x, f x ∂ν) ^ 2 ≤ ν univ * ∫⁻ x, f x ^ 2 ∂ν := by
  refine (pow_le_pow_left' (lint_le hf) 2).trans (le_of_eq ?_)
  rw [mul_pow, half_sq, half_sq, mul_comm]

theorem vol_ball (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : volume (Metric.closedBall w (3 * ρ / 2)) = ENNReal.ofReal (9 / 4 * Real.pi * ρ ^ 2) := by
  have e : ((NNReal.pi : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have h1 : 0 ≤ 3 * ρ / 2 := by positivity
  rw [Complex.volume_closedBall, e, ← ENNReal.ofReal_pow h1, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem lint_two [SFinite P] {f : Ω × ℂ → ℝ} (hf : Measurable f) {S : Set ℂ} (hS : MeasurableSet S) (hv : volume S ≠ ⊤) {b : ℝ≥0∞}
    (hb : ∀ x ∈ S, ∫⁻ ω, ‖f (ω, x)‖ₑ ^ 2 ∂P ≤ b) :
    ∫⁻ ω, (∫⁻ x in S, ‖f (ω, x)‖ₑ) ^ 2 ∂P ≤ volume S * (volume S * b) := by
  have h1 : ∀ ω, (∫⁻ x in S, ‖f (ω, x)‖ₑ) ^ 2 ≤ volume S * ∫⁻ x in S, ‖f (ω, x)‖ₑ ^ 2 := fun ω => by
    have := lint_sq (ν := volume.restrict S) (f := fun x => ‖f (ω, x)‖ₑ) (hf.comp measurable_prodMk_left).enorm.aemeasurable
    rwa [Measure.restrict_apply_univ] at this
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ hv]
  refine mul_le_mul' le_rfl ?_
  have h2 : AEMeasurable (Function.uncurry fun ω x => ‖f (ω, x)‖ₑ ^ 2) (P.prod (volume.restrict S)) := (hf.enorm.pow_const 2).aemeasurable
  rw [lintegral_lintegral_swap h2]
  refine (setLIntegral_mono' hS hb).trans (le_of_eq ?_)
  rw [setLIntegral_const, mul_comm]

/-- `T` is at most `c ∫_S |f|`, and `f` has second moments at most `B` on the disk `S`. -/
theorem l2_disk [SFinite P] {f : Ω × ℂ → ℝ} (hf : Measurable f) {w : ℂ} {ρ M B : ℝ} (hρ : 0 < ρ) (hM : 0 < M) (hB : 0 ≤ B)
    (hb : ∀ x ∈ Metric.closedBall w (3 * ρ / 2), ∫⁻ ω, ‖f (ω, x)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal B) {T : Ω → ℝ}
    (hT : ∀ᵐ ω ∂P, ‖T ω‖ₑ ≤ ENNReal.ofReal (4 * M / ρ ^ 2) * ∫⁻ x in Metric.closedBall w (3 * ρ / 2), ‖f (ω, x)‖ₑ) :
    eLpNorm T 2 P ≤ ENNReal.ofReal (9 * Real.pi * M * √B) := by
  have hp := Real.pi_pos
  have hv := vol_ball w hρ
  have h1 := lint_two hf Metric.isClosed_closedBall.measurableSet (by rw [hv]; exact ENNReal.ofReal_ne_top) hb
  have c0 : 0 ≤ 4 * M / ρ ^ 2 := by positivity
  have c1 : 0 ≤ 9 / 4 * Real.pi * ρ ^ 2 := by positivity
  have c2 : 0 ≤ 9 * Real.pi * M * √B := by positivity
  have h2 : eLpNorm T 2 P ^ 2 ≤ ENNReal.ofReal (9 * Real.pi * M * √B) ^ 2 := by
    rw [sq_eLpNorm]
    calc ∫⁻ ω, ENNReal.ofReal (T ω ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (4 * M / ρ ^ 2) ^ 2 * (∫⁻ x in Metric.closedBall w (3 * ρ / 2), ‖f (ω, x)‖ₑ) ^ 2 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hT] with ω h
          rw [← mul_pow, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
          exact pow_le_pow_left' h 2
      _ ≤ ENNReal.ofReal (4 * M / ρ ^ 2) ^ 2 * (volume (Metric.closedBall w (3 * ρ / 2)) *
            (volume (Metric.closedBall w (3 * ρ / 2)) * ENNReal.ofReal B)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
          exact mul_le_mul' le_rfl h1
      _ = _ := by
          rw [hv, ← ENNReal.ofReal_pow c0, ← ENNReal.ofReal_pow c2, ← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul c1,
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          rw [mul_pow, Real.sq_sqrt hB]
          have : ρ ≠ 0 := hρ.ne'
          field_simp
  refine (ENNReal.rpow_le_rpow_iff (z := 2) two_pos).1 ?_
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  exact h2

end MoT.S03A10A
