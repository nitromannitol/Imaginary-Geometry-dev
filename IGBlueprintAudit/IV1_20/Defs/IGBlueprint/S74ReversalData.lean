import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.S73ChangesData
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Geometry
import Mathlib
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_20.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Radial
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Curves

/-! Copies from `IGBlueprint/S74ReversalData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ordinaryReverse (q ρ μ : ℝ) :=
  let P := wpTrace q ρ μ
  P.map invertedReverse = P ∧
    P.map (conjugateCurve ∘ invertedReverse) = wpTrace q ρ (-μ)

end IGBlueprint

end

end
