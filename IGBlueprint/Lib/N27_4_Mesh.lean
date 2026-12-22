import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_4

/-- A sufficiently fine mesh of principal argument increments recovers the increment
of any continuous lift of the angle. -/
theorem mesh_arg {v : ℝ → ℂ} {a : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hv : ∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ((v t).arg : Real.Angle) = (a t : Real.Angle)) :
    ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ Finset.range (N + 1),
        (v (((i : ℝ) + 1) / ((N : ℝ) + 1)) / v ((i : ℝ) / ((N : ℝ) + 1))).arg)
          = a 1 - a 0 := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous ha) π Real.pi_pos
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with N hN
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hterm : ∀ i ∈ Finset.range (N + 1),
      (v (((i : ℝ) + 1) / ((N : ℝ) + 1)) / v ((i : ℝ) / ((N : ℝ) + 1))).arg
        = a (((i + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - a ((i : ℝ) / ((N : ℝ) + 1)) := by
    intro i hi
    have hiN : (i : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      have : i + 1 ≤ N + 1 := Finset.mem_range.1 hi
      exact_mod_cast this
    have hcast : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    have hs : (i : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩
    have ht : ((i : ℝ) + 1) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN0).2 hiN⟩
    have hdist : dist (((i : ℝ) + 1) / ((N : ℝ) + 1)) ((i : ℝ) / ((N : ℝ) + 1)) < δ := by
      have he : ((i : ℝ) + 1) / ((N : ℝ) + 1) - (i : ℝ) / ((N : ℝ) + 1)
          = 1 / ((N : ℝ) + 1) := by ring
      rw [Real.dist_eq, he, abs_of_pos (by positivity)]
      exact hN
    have hclose := hu _ ht _ hs hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hang : ((v (((i : ℝ) + 1) / ((N : ℝ) + 1)) / v ((i : ℝ) / ((N : ℝ) + 1))).arg :
          Real.Angle)
        = ((a (((i : ℝ) + 1) / ((N : ℝ) + 1)) - a ((i : ℝ) / ((N : ℝ) + 1)) : ℝ) :
          Real.Angle) := by
      rw [Complex.arg_div_coe_angle (hv _ ht) (hv _ hs), h _ ht, h _ hs, Real.Angle.coe_sub]
    have hreal := congrArg Real.Angle.toReal hang
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Real.Angle.toReal_coe_eq_self_iff.2 ⟨hclose.1, hclose.2.le⟩] at hreal
    exact hreal
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub (fun i : ℕ => a ((i : ℝ) / ((N : ℝ) + 1))) (N + 1)]
  have h1 : (((N + 1 : ℕ) : ℝ)) / ((N : ℝ) + 1) = 1 := by
    push_cast
    exact div_self hN0.ne'
  rw [h1, Nat.cast_zero, zero_div]

end IGBlueprint.Lib.N27_4
