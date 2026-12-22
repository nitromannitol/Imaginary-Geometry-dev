import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart

/-! 9.3/23. The cumulative weight is right constant. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem RightCum (w : Word) (s : Side) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, w.cum s u = w.cum s t := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ u in 𝓝[>] t,
      (|((w.atSide s).get i).1| ≤ u ↔ |((w.atSide s).get i).1| ≤ t) := by
    intro i
    rcases le_or_gt |((w.atSide s).get i).1| t with h | h
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact iff_of_true (h.trans (le_of_lt hu)) h
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with u hu
      exact iff_of_false (not_le.2 hu) (not_le.2 h)
  filter_upwards [eventually_all.2 h] with u hu
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hu i) rfl rfl

end IGBlueprint.Lib.N9_3
