import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Radial
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Marks
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Seeds
import Mathlib
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Kernels
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Statements.Thm11
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.couplingMean
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceJumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsBoundedHarmonicExtension
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprintAudit.IV1_16_19.Defs.LQGMetric.Field.ZeroBoundary
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.upperHalfPlaneOpens
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsLocalSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.loewnerGreenEnergy
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.usualAugmentation
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.drivingFiltration
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOptionalHullCoupling
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsCondZeroBoundaryGFF
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsMeasurableKilledDriving
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsPiecewiseConstantBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_jumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_leftLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_rightLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsHarmonicDistOn
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.hittingSigma
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Windows
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Pockets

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
