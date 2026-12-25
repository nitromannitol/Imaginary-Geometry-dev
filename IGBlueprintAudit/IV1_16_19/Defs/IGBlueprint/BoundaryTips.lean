import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Outward
import Mathlib
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Kernels
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Statements.Thm11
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
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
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
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.hittingSigma
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Windows
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Pockets
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Gauges
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Restart
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CounterBands
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Marks
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Walk
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Boundary
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Seeds
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Bands
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Inherited
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CompactExits
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Arms
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S04Path
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S24WindowData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskWindow
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Switches
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Radial
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S28GraphData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S35TargetsData

/-! Copies from `IGBlueprint/BoundaryTips.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def signedIn (k : ℝ) (h : HField) :=
  pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π-2*z.arg)) (-h)

def centeredOut (k : ℝ) (g : HField) :=
  pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (2*z.arg-π)) (-g)

def Word.wallData (w : Word) (K : ℝ) : Steps := ⟨w.heights K,w.breaks⟩

def Steps.exchangeBanks (b : Steps) (c : ℝ) : Steps :=
  ⟨fun x => -b.value (-x⁻¹) + (if x < 0 then -c else c),
    insert 0 (b.changes.image fun x => -x⁻¹)⟩

def Word.outerSteps (w : Word) (K : ℝ) :=
  (w.wallData K).exchangeBanks (-π*chi (dual K))

def Steps.innerWord (b : Steps) (K : ℝ) :=
  (b.exchangeBanks (π*chi (dual K))).word K 0 0

def Steps.moved (b : Steps) (x : ℝ) : Steps :=
  ⟨fun t => b.value (t+x), b.changes.image (fun t => t-x)⟩

def ordinaryAngles := Ioo (-(π/2)) (π/2)

def BoundaryPlan.strict (u : BoundaryPlan) :=
  u.valid ∧ ∀ i ∈ u, i.θ ∈ ordinaryAngles

def Steps.connectorTo (b : Steps) (k x : ℝ) :=
  x = 0 ∨ ∃ s : Side, x ∈ s.ray ∧ ∀ t ∈ Ioo (0 : ℝ) |x|,
    s.sign*t ∉ b.changes → b.reading k (-s.sign*π/2) s (s.sign*t) ≤ -2

namespace Outward

def stepMean (c : Outward) (k : ℝ) :=
  (c.state.w.wallData k).withHeight (-c.state.last*chi k)

def tipWord (c : Outward) (K : ℝ) := (c.stepMean (dual K)).innerWord K
def tipField (c : Outward) (K : ℝ) := signedIn (dual K) c.state.h
def tipChord (c : Outward) (K : ℝ) :=
  jointGraph ((K,c.tipWord K),c.tipField K)

def firstAt (c : Outward) (K : ℝ) (f : SphereMap) (q : Curve) :=
  let a := c.state.past.map f
  let t := q.firstTime {a.finish}
  (c.tipWord K).legal ∧ (c.tipChord K).finish = pole ∧ a.finish ∈ q.trace ∧
  q.part 0 t = (c.tipChord K).map (f ∘ c.state.chart ∘ exchange) ∧
  ∀ s ∈ Ico 0 t, Disjoint (q.part 0 s).trace a.trace

end Outward

end IGBlueprint

end

end
