import IGBlueprint.Lib.N34_4ContDefs
import IGBlueprint.Lib.N34_4Reader44

/-!
# The reader of node 34.4 is continuous

`policy44 i K tip` is holomorphic on the half-plane for every set `K`: if the clipped obstacle together
with the lower half-plane is not connected, the reader is the one of the empty obstacle.
-/

open Set

noncomputable section

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem pre44_empty (c : Code44) : pre44 c ∅ = ∅ := by
  simp [pre44]

theorem safe44_empty (c : Code44) : safe44 c ∅ = ∅ := by
  simp [safe44, pre44_empty]

theorem differentiableOn_policy44 (i : ℕ) (K : Set ℂ) (tip : ℂ) :
    DifferentiableOn ℂ (policy44 i K tip) H := by
  by_cases hc : IsPreconnected (pre44 (code44 i) K ∪ Restart.lowerHalf)
  · exact (policy44_conformal i (bounded_pre44 _ _) hc tip).1
  · have h0 : safe44 (code44 i) K = safe44 (code44 i) ∅ := by
      rw [safe44_empty, safe44, if_neg hc]
    have h1 : map44 (code44 i) K = map44 (code44 i) ∅ := by
      funext ζ
      unfold map44
      rw [h0]
    have h2 : policy44 i K tip = policy44 i ∅ tip := by
      funext w
      simp only [policy44]
      unfold inv44 tip44
      rw [h1]
    rw [h2]
    refine (policy44_conformal i (bounded_pre44 _ _) ?_ tip).1
    rw [pre44_empty, empty_union]
    exact (convex_halfSpace_im_le 0).isPreconnected

theorem cont_policy44 : Cont44 policy44 := fun i K tip =>
  (differentiableOn_policy44 i K tip).continuousOn.mono fun _ hz => hz.1

end IGBlueprint.Lib.N34_4
