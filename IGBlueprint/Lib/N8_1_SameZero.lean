import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_TravelSub
/-! 8.1/92: moving words have the same total weight at zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem SameZero {w : Word} {v : ℕ → Word} (h : PassMoving w v) (s : Side) (n : ℕ) :
    (v n).cum s 0 = w.cum s 0 := by
  have hmap := h.1 n s
  have hlen : ((v n).atSide s).length = (w.atSide s).length := by
    simpa using congrArg List.length hmap
  show (∑ i : Fin ((v n).atSide s).length,
      if |(((v n).atSide s).get i).1| ≤ 0 then (((v n).atSide s).get i).2 else 0) =
    ∑ i : Fin (w.atSide s).length,
      if |((w.atSide s).get i).1| ≤ 0 then ((w.atSide s).get i).2 else 0
  refine Fintype.sum_equiv (finCongr hlen) _ _ (fun i => ?_)
  have hi : i.val < (w.atSide s).length := hlen ▸ i.isLt
  have h2 : (((v n).atSide s).get i).2 = ((w.atSide s).get (finCongr hlen i)).2 := by
    have := congrArg (fun l => l[i.val]?) hmap
    simpa [List.getElem?_map, hi, i.isLt] using this
  have h0 : (((v n).atSide s).get i).1 = 0 ↔ ((w.atSide s).get (finCongr hlen i)).1 = 0 := by
    have := (h.2.1 n s i.val).symm
    simpa [pos, List.getD_eq_getElem?_getD, hi, i.isLt] using this
  simp only [abs_nonpos_iff, h0, h2]

end IGBlueprint.Lib.N8_1StageAlign
