import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N15_1Simple

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! Matching initial arcs extend along a common piece. -/

theorem MatchPoint (a b : Curve) (U V : Set ℝ) (r s t u : ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo r 1) (hu : u ∈ Ioo s 1)
    (hp : U ∪ (a.part 0 r).realTrace = V ∪ (b.part 0 s).realTrace)
    (h : a.part r t = b.part s u) :
    U ∪ (a.part 0 t).realTrace = V ∪ (b.part 0 u).realTrace := by
  have split : ∀ (c : Curve) (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ 1 →
      (c.part 0 y).realTrace = (c.part 0 x).realTrace ∪ (c.part x y).realTrace := by
    intro c x y hx hxy hy
    have e : (c.part 0 y).trace = (c.part 0 x).trace ∪ (c.part x y).trace := by
      rw [N15_1.trace_part c le_rfl (hx.trans hxy) hy, N15_1.trace_part c le_rfl hx (hxy.trans hy),
        N15_1.trace_part c hx hxy hy, ← image_union, Icc_union_Icc_eq_Icc hx hxy]
    unfold Curve.realTrace
    rw [e, preimage_union]
  rw [split a r t hr.1.le ht.1.le ht.2.le, split b s u hs.1.le hu.1.le hu.2.le,
    ← union_assoc, ← union_assoc, hp, h]

end IGBlueprint.Lib.N40_1
