import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib
import MoT.SrfRad

/-!
# 7.4, part C: the marked driver as a function of the reversed gap

`rebuild γ e (L, x)`: from a time `L` and a path `x` (the gap read backwards from `L`) the force point `O_t = (2e/γ) ∫₀ᵗ du / x(L - u)` and
the driver `W_t = O_t - e γ x(L - t)`, both stopped at `L`. This is a Borel map (`measurable_rebuild`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S07N4

/-- The force point. -/
def forceOf (γ e : ℝ) (p : ℝ≥0 × HalfPath) (t : ℝ≥0) : ℝ :=
  2 * e / γ * ∫ u in (0 : ℝ)..(min t p.1 : ℝ≥0), (p.2 (p.1 - u.toNNReal))⁻¹

/-- The time, the driver and the force point. -/
def rebuild (γ e : ℝ) (p : ℝ≥0 × HalfPath) : ℝ≥0 × (ℝ≥0 → ℝ × ℝ) :=
  (p.1, fun t => (forceOf γ e p t - e * γ * p.2 (p.1 - min t p.1), forceOf γ e p t))

theorem continuous_evalP : Continuous fun q : HalfPath × ℝ≥0 => q.1 q.2 := by fun_prop

theorem measurable_forceOf (γ e : ℝ) (t : ℝ≥0) : Measurable fun p : ℝ≥0 × HalfPath => forceOf γ e p t := by
  have h1 : Measurable fun q : (ℝ≥0 × HalfPath) × ℝ => (q.1.2 (q.1.1 - q.2.toNNReal))⁻¹ :=
    (continuous_evalP.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).sub (measurable_real_toNNReal.comp measurable_snd)))).inv
  have hS : MeasurableSet {q : (ℝ≥0 × HalfPath) × ℝ | 0 < q.2 ∧ q.2 ≤ (min t q.1.1 : ℝ≥0)} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd
      (measurable_coe_nnreal_real.comp (measurable_const.min (measurable_fst.comp measurable_fst))))
  have h2 := ((h1.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  refine Measurable.const_mul ?_ _
  convert h2 using 2 with p
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
  rfl

theorem measurable_rebuild (γ e : ℝ) : Measurable (rebuild γ e) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun t => ?_)
  refine Measurable.prodMk ((measurable_forceOf γ e t).sub (Measurable.const_mul ?_ _)) (measurable_forceOf γ e t)
  exact continuous_evalP.measurable.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_const.min measurable_fst)))

/-- If `O`, `W` and the reversed gap satisfy the equations up to `L`, they are the rebuilt ones. -/
theorem rebuild_eq {γ e : ℝ} {L : ℝ≥0} {x : HalfPath} {W O : ℝ≥0 → ℝ}
    (hO : ∀ t ≤ L, O t = 2 * e / γ * ∫ u in (0 : ℝ)..t, (x (L - u.toNNReal))⁻¹)
    (hW : ∀ t ≤ L, O t - W t = e * γ * x (L - t)) :
    rebuild γ e (L, x) = (L, fun t => (W (min t L), O (min t L))) := by
  refine Prod.ext rfl (funext fun t => ?_)
  have h : forceOf γ e (L, x) t = O (min t L) := (hO _ (min_le_right _ _)).symm
  refine Prod.ext ?_ h
  show forceOf γ e (L, x) t - e * γ * x (L - min t L) = W (min t L)
  rw [h, ← hW _ (min_le_right _ _)]; ring

end MoT.S07N4
