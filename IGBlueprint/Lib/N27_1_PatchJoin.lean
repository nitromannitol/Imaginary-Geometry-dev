import IGBlueprint.Lib.N27_1CorridorFit

/-! Node 27.1, card 80: the raised patch meets each contact patch. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

def contactPatch (x r : ℝ) := ball (x : ℂ) r ∩ IGBlueprint.H

def raisedPatch (R r : ℝ) := ball (0 : ℂ) R ∩ {z : ℂ | r/4 < z.im}

def joinedPatch (x y r R : ℝ) :=
  (raisedPatch R r ∪ contactPatch x r) ∪ contactPatch y r

theorem PatchJoin {x r R : ℝ} (hr : 0 < r) (hx : |x| + r < R) :
    (raisedPatch R r ∩ contactPatch x r).Nonempty := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (x : ℂ) + ((r/2 : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have him : z.im = r/2 := by rw [hz]; simp
  have hn : ‖((r/2 : ℝ) : ℂ) * Complex.I‖ = r/2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨z, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mem_ball_zero_iff, hz]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hn, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · show r/4 < z.im
    rw [him]; linarith
  · rw [mem_ball, hz, dist_eq_norm, add_sub_cancel_left, hn]
    linarith
  · show 0 < z.im
    rw [him]; linarith

end IGBlueprint.Lib.N27_1
