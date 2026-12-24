import IGBlueprint.Meetings

/-!
# IG IV 1.9, piece K5 (b): the planar lemma for the other order of a crossing

If the path `b` changes sides across the arc `a` at the times `q`, then near `q.1` the path `a`
has points strictly on both sides of every straightening of `b` at `q.2`. So `a` does not stay on
one closed side of `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

/-- **A crossing is seen from both paths.** -/
theorem both_sides_of_crossPairs {a b : Passage} {q : ℝ × ℝ} (h : q ∈ a.crossPairs b)
    {g : Flattening} (hg : g.straight b q.2) (e : Side) :
    ∃ᶠ u in 𝓝 q.1, 0 < g.height e a u := by
  sorry

end IGBlueprint.PrintedIV
