import MoT.Anc12Weld

/-! # Definitions and lemmas for `Anc_12_2` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- All data of a configuration, as an element of a measurable space. -/
def Weld.data (x : Weld) : (HField × Curve) × Measure ℝ × Measure ℂ := ((x.h, x.c), x.ray, x.seam)

end MoT.Anc
