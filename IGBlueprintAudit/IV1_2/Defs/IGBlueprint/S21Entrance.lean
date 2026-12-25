import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S21Radial
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Marks
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Seeds
import Mathlib
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.Statements.Thm11
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_2.Defs.LQGMetric.Field.ZeroBoundary
import IGBlueprintAudit.IV1_2.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_2.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Windows

/-! Copies from `IGBlueprint/S21Entrance.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def diskReduction (r : ℝ) (x : DiskPair) :=
  (x.1,reduceField r (restrictField punctured x.2))

def ExteriorRestart (p : Seed) (J : Measure (PlanePair p)) :=
  ∃ L, DiskKernels p.q p.b p.C L ∧
    ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
      Given J (fun x => x.1.record p.ρ (τ x.1))
        (fun x => (x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2))
        (fun z => (L z.2.2).map (diskReduction p.r))

def IsEntrance (p : Seed) (J : Measure (PlanePair p)) :=
  Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
  (∀ᵐ x ∂J, x.1.canonical) ∧ ExteriorRestart p J

def entrance (p : Seed) := Classical.epsilon (IsEntrance p)

end IGBlueprint

end

end
