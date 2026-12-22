import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn

/-! 27.1: a path from the real side into the upper half of a convex set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem InteriorPath {K : Set ℂ} (hcv : Convex ℝ K) {x r : ℝ} (hr : (r : ℂ) ∈ K)
    (hne : r ≠ x) {z : ℂ} (hz : z ∈ K) (him : 0 < z.im) :
    ∃ w : unitInterval → ℂ, Continuous w ∧ (∀ t, w t ∈ K) ∧ (∀ t, w t ≠ (x : ℂ)) ∧
      w 0 = r ∧ w 1 = z ∧ ∀ t, 0 < t → 0 < (w t).im := by

  have e1 : ∀ t : unitInterval, ((1 - (t : ℝ)) • (r : ℂ) + (t : ℝ) • z).im = (t : ℝ) * z.im :=
    fun t => by simp [Complex.add_im, Complex.smul_im]
  refine ⟨fun t => (1 - (t : ℝ)) • (r : ℂ) + (t : ℝ) • z, by fun_prop,
    fun t => hcv hr hz (sub_nonneg.2 t.2.2) t.2.1 (by ring), fun t h => ?_, by simp, by simp,
    fun t ht => ?_⟩
  · have h1 := congrArg Complex.im h
    rw [e1, Complex.ofReal_im] at h1
    have h0 : (t : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_right him.ne'
    have h2 : (1 - (t : ℝ)) • (r : ℂ) + (t : ℝ) • z = (x : ℂ) := h
    rw [h0, sub_zero, one_smul, zero_smul, add_zero] at h2
    exact hne (Complex.ofReal_injective h2)
  · show 0 < ((1 - (t : ℝ)) • (r : ℂ) + (t : ℝ) • z).im
    rw [e1]
    exact mul_pos (show (0 : ℝ) < t from Subtype.coe_lt_coe.2 ht) him

end IGBlueprint.Lib.N27_1
