import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RadialMarkov
import Mathlib
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Kernels
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.couplingMean
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceJumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsBoundedHarmonicExtension
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.usualAugmentation
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.drivingFiltration
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Statements.Thm11
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprintAudit.IV1_16_19.Defs.LQGMetric.Field.ZeroBoundary
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.upperHalfPlaneOpens
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsLocalSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.loewnerGreenEnergy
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
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.hittingSigma
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Seeds
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Marks

/-! Copies from `IGBlueprint/S21Radial.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The joint kernel indexed by an ordered lifted state. Each fiber
uses one version of the ambient mean for all the indicated stops. -/
def DiskKernels (q b C : ℝ) (L : CircleWord → Measure DiskPair) :=
  ProbKernelOn {a | a.ordered} L ∧
  ∀ a : CircleWord, a.ordered →
    let P := L a
    let μ := b/Real.sqrt q
    Coupling P (radial q μ a) (gffLaw dWin (a.harmonic q C)) ∧
    GFF P (fun x => a.absolute q b x.2) (a.harmonic q C + insertion (a.strength q) b) ∧
    ∃ M : Radial → ℝ≥0 → DiskField,
      (∀ᵐ r ∂radial q μ a, r.sealedMeans a q b C (M r)) ∧
      ∀ τ : Radial → ℝ≥0, RecordStop (radial q μ a) Radial.past τ →
        let ν := P.restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life}
        let H := fun x : DiskPair => x.1.record a (τ x.1)
        let A := fun x : DiskPair => x.1.residual (τ x.1)
        let m := fun x : DiskPair => M x.1 (τ x.1)
        GreenGiven ν (readSigma ν H) Prod.snd m A ∧
        FieldMartAt ν (fun t x => x.1.innovation a q b t)
          (fun x => τ x.1) (fun x => x.1.poisson) (a.harmonic q C) A m ∧
        Given ν H (fun x => (x.1.rest (τ x.1),
          x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)) (fun z => L z.2.2)

def diskK (q b C : ℝ) := Classical.epsilon (DiskKernels q b C)

end IGBlueprint

end

end
