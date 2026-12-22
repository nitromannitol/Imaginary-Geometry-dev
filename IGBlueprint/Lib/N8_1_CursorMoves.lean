import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N7_3ActiveStep

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric

def afterFire (p : CodedCursor) (a : Stage) : CodedCursor :=
  let d := N42_1RecordOperations.mapCurve p.1 (Curve.ofRaw (PathMeasurable.raw a))
  if a.life = ⊤ then (p.1,p.2.1,true,p.2.2.2.join d)
  else (N42_1RecordOperations.compCode (p.1,N42_1StageChartCode.chartCode a a.life.toNNReal),
    N42_1WordReads.rewordC a p.2.1 a.life.toNNReal,false,p.2.2.2.join d)

def afterWalk (k : ℝ) (s : Side) (p : CodedCursor) : CodedCursor :=
  if p.2.1.sites s ∩ s.ray = ∅ then
    (p.1,p.2.1,true,p.2.2.2.join (N42_1RecordOperations.mapCurve p.1 (alongRay s)))
  else
    let x := N7_3Geometry.connectX s p.2.1
    (N42_1RecordOperations.compCode (p.1,N42_1RecordOperations.translateCode x),
      N42_1RootCode.root k p.2.1 x,false,p.2.2.2.join
        (N42_1RecordOperations.mapCurve p.1 (Curve.ofRaw (N42_1RecordOperations.rawLine x))))

set_option maxHeartbeats 1000000 in
attribute [local irreducible] sampleStage N42_1WordReads.rewordC N62_4.activeCode in
/-- Both cursor moves are measurable. -/
theorem CursorMoves (k : ℝ) (s : Side) (p : CodedCursor) :
    Measurable (afterFire p) ∧ Measurable (afterWalk k s) := by
  constructor
  · have hd := N42_1RecordOperations.measurable_mapCurve.comp
      ((measurable_const (a := p.1)).prodMk PathMeasurable.measurable_path')
    have hpast := CurveMeas.measurable_join.comp ((measurable_const (a := p.2.2.2)).prodMk hd)
    have ht := ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
    have hchart := N42_1RecordOperations.measurable_compCode.comp
      ((measurable_const (a := p.1)).prodMk
        (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)))
    have hw := measurable_reword_stage.comp
      ((measurable_id.prodMk (measurable_const (a := p.2.1))).prodMk ht)
    unfold afterFire
    dsimp only
    refine Measurable.ite (measurableSet_eq_fun PathMeasurable.measurable_life measurable_const) ?_ ?_
    · exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk hpast))
    · exact hchart.prodMk (hw.prodMk (measurable_const.prodMk hpast))
  · have hF : Measurable fun q : CodedCursor => q.1 := measurable_fst
    have hw : Measurable fun q : CodedCursor => q.2.1 := measurable_fst.comp measurable_snd
    have hpast : Measurable fun q : CodedCursor => q.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hx : Measurable fun q : CodedCursor => N7_3Geometry.connectX s q.2.1 :=
      (N7_3Geometry.measurable_connectX s).comp hw
    have hE : MeasurableSet {q : CodedCursor | q.2.1.sites s ∩ s.ray = ∅} :=
      (measurableSet_sites_ray_empty s).preimage hw
    unfold afterWalk
    dsimp only
    refine Measurable.ite hE ?_ ?_
    · have hd := N42_1RecordOperations.measurable_mapCurve.comp
        (hF.prodMk (measurable_const (a := alongRay s)))
      exact hF.prodMk (hw.prodMk (measurable_const.prodMk
        (CurveMeas.measurable_join.comp (hpast.prodMk hd))))
    · have hchart := N42_1RecordOperations.measurable_compCode.comp
        (hF.prodMk (N42_1RecordOperations.measurable_translateCode.comp hx))
      have hw' := (measurable_atNewRoot k).comp (hw.prodMk hx)
      have hd := N42_1RecordOperations.measurable_mapCurve.comp
        (hF.prodMk (CurveBorel.continuous_ofRaw.measurable.comp
          (N42_1RecordOperations.measurable_rawLine.comp hx)))
      exact hchart.prodMk (hw'.prodMk (measurable_const.prodMk
        (CurveMeas.measurable_join.comp (hpast.prodMk hd))))

end IGBlueprint.Lib.N8_1StageAlign
