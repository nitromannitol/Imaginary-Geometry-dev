import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Laws
import Mathlib
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_18.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_18.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.S03Data

/-! Copies from `IGBlueprint/S19Data.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def antiSymmetric (μ : Measure Curve) :=
  ∀ a : ℝ, 0 < a → inChart (dilation a ∘ antiExchange) (backwards μ) = μ

end IGBlueprint

end

end
