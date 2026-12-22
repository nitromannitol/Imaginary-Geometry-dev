import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_ProjectLift
import IGBlueprint.Lib.N27_1_ShortExp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ProjectLocal {a : Passage} (ho : IsOpen a.I) (hc : ContinuousOn a.pos a.I)
    (hi : InjOn a.pos a.I) (ha : liftedSecants a.I a.pos a.arg)
    (z : ℂ) {s : ℝ} (hs : s ∈ a.I) :
    (a.project z).localArc s := by
  obtain ⟨d, hd, hsub, hq⟩ := ShortExp ho hc hi hs
  have hlift := ProjectLift hsub ha (hc.mono hsub) (hi.mono hsub) hq z
  refine ⟨d, hd, hsub, ?_, ?_, hlift⟩
  · exact (Complex.continuous_exp.comp_continuousOn (hc.mono hsub)).add continuousOn_const
  · intro x hx y hy hxy
    have key : ∀ u ∈ Icc (s-d) (s+d), ∀ t ∈ Icc (s-d) (s+d), u < t →
        (a.project z).pos t ≠ (a.project z).pos u := by
      intro u hu t ht hut h
      exact (hlift.2 (u, t) ⟨hu, ht, hut⟩).1 (sub_eq_zero.2 h)
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy.symm (key x hx y hy h)
    · exact h
    · exact absurd hxy (key y hy x hx h)

end IGBlueprint.Lib.N27_1
