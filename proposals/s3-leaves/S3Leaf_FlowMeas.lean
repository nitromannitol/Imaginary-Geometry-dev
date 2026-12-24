import IGBlueprint.Lib.N78_Kme

/-! Node 78.1, the flow part: the flow mean is measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3.S3Leaf.Meas

/-- The flow mean is measurable in the word, the curve and the point. -/
theorem measurable_flowMean (q : ℝ) (hq : 0 < q) (hq4 : q < 4) :
    Measurable fun x : Word × Curve × ℂ => flowMean q x.1 x.2.1 x.2.2 :=
  IGBlueprint.Lib.N78_Kme.flowMeas q hq hq4

end IGBlueprint.E3.S3Leaf.Meas
