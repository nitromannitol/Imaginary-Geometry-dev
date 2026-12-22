import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_FireLaw
import IGBlueprint.Lib.N8_1_TravelSub

/-! The chart code of a finite fire, evaluated at the tip. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont


/-- The chart of a stage at its own lifetime, as a code. -/
def zCode (a : Stage) : Chart8 :=
  N42_1StageChartCode.chartCode a a.life.toNNReal

theorem ZCodeTip {k : ℝ} {s : Side} {w : Word} {a : Stage}
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) :
    (∀ z : N42_1ChartRead.K, zCode a z = a.zipChart a.life.toNNReal z) ∧
    (∀ z, zCode a z ∈ closure half) ∧ foldChart (zCode a) (pt 0) = a.path.finish ∧
    a.path.finish = pt (a.η a.life.toNNReal) := by
  obtain ⟨hg, hW, hW0, -, -, -, -, hfin, -⟩ := ha
  obtain ⟨hc, hm, he, h0, -⟩ := hfin ht
  have h1 : ∀ z : N42_1ChartRead.K, zCode a z = a.zipChart a.life.toNNReal z :=
    fun z => N42_1StageChartCode.chartCode_eq hW hW0 _ hc he z
  have hfinish : a.path.finish = pt (a.η a.life.toNNReal) := by
    have hgood := PathMeasurable.good_of_generated hg
    rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply,
      if_pos hgood]
    show a.fromTime 1 = _
    unfold Stage.fromTime Stage.endPoint
    rw [if_neg (lt_irrefl (1 : ℝ)), if_neg ht]
  refine ⟨h1, fun z => ?_, ?_, hfinish⟩
  · rw [h1]; exact hm z.2
  · have hz : (pt 0 : Sph) ∈ closure half := N1_1.pt_mem_cl (by simp)
    have : foldChart (zCode a) (pt 0) = zCode a ⟨pt 0, hz⟩ := by
      unfold foldChart
      rw [Function.comp_apply, foldS_eqOn hz]
      simp [N42_1ChartRead.eval, hz]
    rw [this, h1, hfinish]
    exact h0

end IGBlueprint.Lib.N8_1StageAlign
