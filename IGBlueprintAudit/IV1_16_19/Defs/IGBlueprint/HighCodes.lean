import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighSlit
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Geometry
import Mathlib
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Kernels
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Statements.Thm11
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Meetings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S24WindowData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Gauges
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskWindow
import IGBlueprintAudit.IV1_16_19.Defs.LQGMetric.Field.ZeroBoundary
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S22Data
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Seeds
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.couplingMean
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsBoundedHarmonicExtension
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceJumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.usualAugmentation
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.drivingFiltration
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsLocalSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.loewnerGreenEnergy
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.upperHalfPlaneOpens
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOptionalHullCoupling
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsPiecewiseConstantBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsCondZeroBoundaryGFF
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsMeasurableKilledDriving
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_jumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_leftLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_rightLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsHarmonicDistOn
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.hittingSigma
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Windows
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Marks
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Radial
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Pockets
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CompactExits
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Entrance
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LogDriving
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RayFamilies
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Boundary

/-! Copies from `IGBlueprint/HighCodes.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A complete marked arm. If there is a second stage the orientation
flags and start are determined by color and the first landing gap. -/
structure MatchedArm where
  incoming : Ray
  gap : ℝ
  restart : Option (Word × Stage)
  path : Curve
  finalGap : ℝ

namespace ArmInput

def asLeft (a : ArmInput) (s : Side) := s.select a a.mirrored
def flipMap (s : Side) : SphereMap := s.select id mirror

/-- In this frame a wrong landing can be continued with the old
opening as target and the old right interval on the left of zero. -/
def launch (a : ArmInput) (s : Side) :=
  let b := a.asLeft s
  if b.large then b.exchangedPositive else b

def restore (a : ArmInput) (s : Side) : SphereMap :=
  flipMap s ∘ if (a.asLeft s).large then antiExchange else id

def slit (a : ArmInput) := Classical.epsilon fun l : ArmSlit => l.valid a

def contactGap (a : ArmInput) (s : Side) :=
  let x := a.land s
  if x ∈ s.ray then -a.w.cum s |x| * lam a.K else
    let r := a.w.cum s.opp |x|
    (2+r)*lam a.K - if r < 0 then 0 else period a.k

def arm (a : ArmInput) (s : Side) : MatchedArm :=
  let g := a.contactGap s
  let i := a.incoming s
  let c := a.initial s
  if a.land s ∈ s.ray then ⟨i,g,none,c,g⟩ else
    let b := a.launch s
    let l := b.slit
    let z := c.join ((l.tail b).map (a.restore s))
    ⟨i,g,some (l.word b,l.second b),z,-a.w.cum s |(value z.finish).re| * lam a.K⟩

def arms (a : ArmInput) := (a.arm Side.left,a.arm Side.right)

end ArmInput

def atLabel (K : ℝ) (w : Word) (z : ℂ) (g : HField) : ArmInput := ⟨K,w,z,-g⟩

def exchangeSigned (K : ℝ) (g : HField) := -exchangeField (dual K) (-g)

def matchingPair (K : ℝ) (w : Word) (z : ℂ) (g : HField) :=
  (atLabel K w z g).arms

end IGBlueprint

end

end
