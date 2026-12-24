import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N78_Ends
import IGBlueprint.Lib.N77_5RlvTop

/-! Node 78.1, three pieces of the root in its words: `geometry_ae` (77.2), `ends_ae` (`N78_Ends`), `retained_measurable` (`N77_5RlvTop`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem geometry_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) :=
  IGBlueprint.Lib.N77_5Rlv.geometry_ae p hp P hP

/-- For levels `u + s, u + t ≤ -2` the two retained stubs are in order and end in single tips, almost surely:
`singleTip` from `SingleTips` and `capTime (u + s) < outerTime (u + t)` by the Koebe bounds (the prefix is in
`|z| ≤ 4e^(u+s)`, the end in `|z| ≥ e^(-(u+t))/4`). So the restriction of `P` to `singleEnds` is `P`, and every piece
below takes `J = P`. For larger levels the event is a condition on the crossing and the pieces would be false. Writer:
us. -/
theorem ends_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (s t : ℚ) (hs : u + s ≤ -2) (ht : u + t ≤ -2) :
    ∀ᵐ x ∂P, singleEnds x.1 (u + s) (u + t) := by
  filter_upwards [geometry_ae p P hp hP u hu, hu] with x a b
  exact ⟨(b s).1, (b t).2, IGBlueprint.Lib.N78_Ends.capTime_lt_outerAt a.1 a.2.1 a.2.2 hs ht⟩

theorem retained_measurable (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (s t : ℚ) :
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 (u + s) (u + t)} P ∧
      AEMeasurable (fun x : DirectedPair => retainedPair x.1 (u + s) (u + t))
        (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) :=
  IGBlueprint.Lib.N77_5Rlv.retained_real p P hp hP (u + s) (u + t)

end IGBlueprint.E3
