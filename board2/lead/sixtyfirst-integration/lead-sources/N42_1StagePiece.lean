import IGBlueprint.Lib.N42_1StageCurve

/-! A single Borel reader of the full or finite actual directed stage,
with the same finite and infinite representatives as the outward record. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StagePiece

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

def flowPiece (p : Stage × ℝ≥0∞) : Curve :=
  if p.2=⊤ then Curve.ofRaw (PathMeasurable.raw p.1)
  else N42_1StageCurve.segment p.1 p.2.toNNReal

private theorem full_measurable : Measurable (fun p : Stage × ℝ≥0∞=>Curve.ofRaw (PathMeasurable.raw p.1)) :=
  PathMeasurable.measurable_path'.comp (measurable_fst : Measurable (Prod.fst : Stage × ℝ≥0∞→Stage))

private theorem finite_measurable : Measurable (fun p : Stage × ℝ≥0∞=>N42_1StageCurve.segment p.1 p.2.toNNReal) := by
  let R : Stage × ℝ≥0∞ → Stage × ℝ≥0 := fun p=>(p.1,p.2.toNNReal)
  have hR : Measurable R := measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp measurable_snd)
  change Measurable ((fun q : Stage × ℝ≥0=>N42_1StageCurve.segment q.1 q.2) ∘ R)
  exact N42_1StageCurve.measurable_segment.comp hR

set_option maxHeartbeats 1000000 in
theorem measurable_flowPiece : Measurable flowPiece := by
  let E : Set (Stage × ℝ≥0∞) := {p | p.2=⊤}
  have hE : MeasurableSet E := measurable_snd (measurableSet_singleton ⊤)
  exact Measurable.piecewise hE full_measurable finite_measurable

end IGBlueprint.Lib.N42_1StagePiece

#print axioms IGBlueprint.Lib.N42_1StagePiece.measurable_flowPiece
