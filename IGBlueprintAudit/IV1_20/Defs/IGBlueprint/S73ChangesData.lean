import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.RadialMarkov
import Mathlib
import IGBlueprintAudit.IV1_20.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Radial
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Curves

/-! Copies from `IGBlueprint/S73ChangesData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def invertedReverse (A : Curve) := A.rev.map invert
def conjugateCurve (A : Curve) := A.map (atInfinity star)

end IGBlueprint

end

end
