import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Geometry
import Mathlib
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.Statements.Thm11
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S21Entrance
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S22Data
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_2.Defs.LQGMetric.Field.ZeroBoundary
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Seeds
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_2.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Chordal
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_2.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Windows
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Marks
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S21Radial
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.CompactExits

/-! Copies from `IGBlueprint/S28GraphData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A measurable version of the *normalized* capacity trace given
the regular field modulo its common period. -/
def PlaneVersion (p : Seed) (F : WPField p.r → PlaneRay) :=
  Measurable F ∧ ∀ᵐ x ∂entrance p, F x.2 = x.1

end IGBlueprint

end

end
