import IGBlueprint.Lib.N27_1_PatchJoin

/-! Node 27.1, card 82: only the two contact intervals reach the real line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem PatchShore {x y r R t : ℝ} (hr : 0 < r)
    (ht : (t : ℂ) ∈ closure (joinedPatch x y r R)) :
    t ∈ closedBall x r ∨ t ∈ closedBall y r := by
  rw [joinedPatch, closure_union, closure_union] at ht
  have key : ∀ u : ℝ, (t : ℂ) ∈ closure (contactPatch u r) → t ∈ closedBall u r := by
    intro u hu
    have : (t : ℂ) ∈ closedBall (u : ℂ) r :=
      closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall hu
    rw [mem_closedBall] at this ⊢
    rwa [Complex.isometry_ofReal.dist_eq] at this
  rcases ht with (h | h) | h
  · have : (t : ℂ) ∈ {z : ℂ | r/4 ≤ z.im} :=
      closure_minimal (fun z (hz : z ∈ raisedPatch R r) => le_of_lt (show r/4 < z.im from hz.2))
        (isClosed_le continuous_const Complex.continuous_im) h
    have h' : r/4 ≤ (t : ℂ).im := this
    rw [Complex.ofReal_im] at h'
    linarith
  · exact Or.inl (key x h)
  · exact Or.inr (key y h)

end IGBlueprint.Lib.N27_1
