import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N7_4CurveTools

/-!
# The part of a join after its first curve

A walk grows by joining a new segment to its past, and a piece of the walk is the part of
the new past after the old one.  These lemmas say that this part is the segment.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N10_7
open IGBlueprint

/-- A curve after a constant curve at its own start is the curve itself. -/
theorem after_const {c : Curve} {z : Sph} (hs : c.start = z) (hc : 0 < N1_1.Lc c) :
    c.after (Curve.const z) = c := by
  have h0 : c.part 0 0 = Curve.const z := by
    rw [N7_4.part_self_eq_const]; exact congrArg _ hs
  rw [← h0, StrongMarkov.after_part hc ⟨le_rfl, zero_le_one⟩, StrongMarkov.part_zero_one']

/-- The first segment of a walk: it follows the constant past at the origin. -/
theorem after_const_join {b : Curve} (hb : b.start = pt 0) (hc : 0 < N1_1.Lc b) :
    ((Curve.const (pt 0)).join b).after (Curve.const (pt 0)) = b := by
  rw [N7_3Geometry.const_join_eq hb, after_const hb hc]

/-- A later segment: the part of a matched join after its first curve is the second curve. -/
theorem after_join {a b : Curve} (hab : a.finish = b.start)
    (ha : ∃ x ∈ unitInterval, a.run x ≠ a.run 0) (hb : b.start ≠ b.finish)
    (hc : 0 < N1_1.Lc (a.join b)) : (a.join b).after a = b := by
  obtain ⟨θ, h0, h1, hpa, hpb⟩ := N1_1J.join_parts hab ha hb
  have h := StrongMarkov.after_part hc (τ := θ) ⟨h0.le, h1.le⟩
  rwa [hpa, hpb] at h

end IGBlueprint.Lib.N10_7
