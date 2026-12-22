import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N27_1_StraightReach

/-! 27.1: a real point reaches nearby upper points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

theorem RealLeg {D : Set ℂ} {x : ℝ} {u : ℂ} {r : ℝ}
    (hu : u ∈ ball (x : ℂ) r ∩ IGBlueprint.H)
    (hx : (x : ℂ) ∈ D) (hs : ball (x : ℂ) r ∩ IGBlueprint.H ⊆ D) :
    simpleReach D (x : ℂ) u ∧ simpleReach D u (x : ℂ) := by

  have hxr : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self (dist_nonneg.trans_lt hu.1)
  have hui : 0 < u.im := hu.2
  have hne : (x : ℂ) ≠ u := by
    intro h
    rw [← h] at hui
    simp at hui
  have hcv : ∀ t ∈ Icc (0 : ℝ) 1, (x : ℂ) + (t : ℂ) * (u - x) ∈ ball (x : ℂ) r := by
    intro t ht
    have h := (convex_ball (x : ℂ) r) hxr hu.1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    simp only [Complex.real_smul]
    push_cast
    ring
  have him : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * (u - x)).im = t * u.im := by
    intro t
    simp
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (x : ℂ) + (t : ℂ) * (u - x) ∈ D := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      simpa using hx
    · refine hs ⟨hcv t ht, ?_⟩
      show 0 < ((x : ℂ) + (t : ℂ) * (u - x)).im
      rw [him]
      exact mul_pos h hui
  refine ⟨StraightReach hne hmem, StraightReach hne.symm fun t ht => ?_⟩
  have e : u + (t : ℂ) * ((x : ℂ) - u) = (x : ℂ) + ((1-t : ℝ) : ℂ) * (u - x) := by
    push_cast
    ring
  rw [e]
  exact hmem (1-t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

end IGBlueprint.Lib.N27_1
