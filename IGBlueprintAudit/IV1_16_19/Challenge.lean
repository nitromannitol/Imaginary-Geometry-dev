import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S71SummaryData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S36JordanData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S42OccupiedData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighSlit
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Kernels
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Statements.Thm11
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.IV1_16_19.Defs.LQGMetric.Field.ZeroBoundary
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.upperHalfPlaneOpens
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.couplingMean
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Pockets
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.forceJumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsBoundedHarmonicExtension
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.usualAugmentation
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.drivingFiltration
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOptionalHullCoupling
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsPiecewiseConstantBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_jumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_leftLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_rightLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsCondZeroBoundaryGFF
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.loewnerGreenEnergy
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsLocalSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsHarmonicDistOn
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsMeasurableKilledDriving
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.hittingSigma
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Windows
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Gauges
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CounterBands
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Restart
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Bands
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Walk
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Inherited
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CompactExits
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Arms
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Boundary
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S04Path
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Seeds
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S24WindowData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskWindow
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RayFamilies
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Marks
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Traversals
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S23
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S22Data
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LogDriving
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Entrance
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Meetings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Radial
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S28GraphData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Candidates
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Capacity
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S25FieldsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S53DualData
import Mathlib
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Lenses
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Outward
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Switches
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S29LiftsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Targets
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S35FusionData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S40ProgramsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PlaneSwitches
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LensFields
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S31WindingData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S31NetsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RadialCover
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RegularStarts
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.SectorGaps
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S44OrderData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Inward
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S34CellsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S33AreaData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.ContourCells
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S32WallsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S32ContourData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S32OrderData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S19Data
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighCodes
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HalfRays
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S35TargetsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S31BanksData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S68OrderData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LowConcat
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S62CornerData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S62ChordsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S60ShoreData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CoverKernelsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.JoiningData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S34Arc
import Batteries.Tactic.OpenPrivate
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S18Data
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S51TourData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49FillData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.FusionCells
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.BoundaryTour
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49SplitData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S51BoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49RootData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49SeparatedData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fillings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S70RangeData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S66ProperData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S59SideData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.BoundaryTips
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S69CopiesData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HitPrograms
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S65OriginalData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S60LapData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S64TurnData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S64RecordsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S47TipsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S62JumpsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S46DualData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S47HighData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.OccupiedStrip
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LowStopsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.JordanOrder
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighOrder

/-! # Imaginary Geometry IV, Theorems 1.16 and 1.19: space-filling SLE and its time reversal.

This file and the files under `Defs/` and `../Common/` import Mathlib only. Each of those holds the declarations which the statement uses
from one file of the library, under their own names, and imports the same parts of Mathlib as that file. The comparator checks that each of them is identical to the
one the proof is checked against. The theorems are at the end.
-/

/-! ## The statement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

/-! ## Statement definitions -/

namespace IGBlueprintAudit.IV1_16_19

/-- For `4 < K < 8`, what the definitions pick by `Classical.epsilon` along the order of the branches. For each
interior point: the two boundaries of the lifted branch exist and are unique, and on each side there is a first
access at which the branch stops, which `matchingAccess` is. The tree filling has its defining property and is
unique. (The two other chosen curves, `plainFill` and `highFill`, have this in the theorems themselves.) -/
def ChoicesExist (K : ℝ) (w : Word) : Prop :=
  (∀ u ∈ H, ∀ᵐ g ∂w.field K,
    (∃! Z, properShape K w u g Z) ∧
    ∀ s : Side,
      let X := stoppedBank K w u g s
      matchingAccess K w u g s ∈ stopCandidates K w u g s X ∧
        IsLeast (StopAccess.time '' stopCandidates K w u g s X) (matchingAccess K w u g s).time) ∧
  toursBoundary K w (treeFill K w) ∧
  ∀ G, toursBoundary K w G → G =ᵐ[w.field K] treeFill K w

/-- `Curve.rep`, which `Curve.run` and the maps of curves read, is picked by `Classical.epsilon`: every curve has
one and only one representative of constant clock speed. -/
def RepExists : Prop :=
  ∀ c : Curve, ∃! p : RawCurve, Curve.ofRaw p = c ∧ ∀ t : unitInterval, Curve.clock p t = (t : ℝ) * Curve.clock p 1

/-- The word's field is given by two choices (`Classical.epsilon`): its mean and the field itself. The field is a
free boundary field with that mean, which is the bounded harmonic extension of the boundary heights. The curves which
`targetBranch` reads (the graph, and the branches to interior and to boundary targets) have their defining couplings
with it. This holds for every `4 < K` and every branching word. -/
def TargetsCertified (K : ℝ) (w : Word) : Prop :=
  GFF (w.field K) id (w.mean K) ∧
  InteractingSLE.IsBoundedHarmonicExtension (w.heights K) w.marks (w.mean K) ∧
  FieldGraph K w (graphPath K w) ∧
  (∀ u ∈ H, interiorGraph K w u ∧
    ∀ (U : Region) (x y : Sph) (f : SphereMap), StripChart f U x y → ∀ᵐ h ∂w.field K,
      let r := radialTarget K w u h
      Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
        (K < 8 → r.fuses (w.circular K u))) ∧
  ∀ e, e ≠ 0 → boundaryGraph K w e

/-- The curves of `TargetsCertified` are read off laws which are themselves choices: the coupled law of a word, the
disk kernels, and the law of the radial process. Each of these has its defining property. -/
def KernelsCertified (K : ℝ) : Prop :=
  (∀ v : Word, v.ordered → IsCoupledLaw K v (coupled K v)) ∧
  (∀ C : ℝ, DiskKernels K 0 C (diskK K 0 C)) ∧
  ∀ a : CircleWord, a.ordered → RadialLaw K (0/Real.sqrt K) a (radial K (0/Real.sqrt K) a)

end IGBlueprintAudit.IV1_16_19

theorem IGBlueprintAudit.iv_1_16_19_forms (K : ℝ) (hK : 4 < K) :
    (∀ (w : Word) (u : ℂ) (D : HitBook), w.branching K → u ∈ H →
      D.forProfile w u →
      (K < 8 → lowerProper K w u ∧ lowProgramRange D K w u) ∧
      (8 ≤ K → upperProper D K w u)) ∧
    (∀ p : Seed, p.sector K → conicalConclusion K p) ∧
    IGBlueprintAudit.IV1_16_19.RepExists ∧
    (∀ w : Word, K < 8 → w.stoppedProfile K → IGBlueprintAudit.IV1_16_19.ChoicesExist K w) ∧
    (∀ w : Word, w.branching K → IGBlueprintAudit.IV1_16_19.TargetsCertified K w) ∧
    IGBlueprintAudit.IV1_16_19.KernelsCertified K ∧
    ∀ (w : Word) (U : Window) (f : SphereMap) (a b : Sph),
      w.stoppedProfile K → Bornology.IsBounded (points U) →
      StripChart f (onSphere U) a b →
      physicalFilling K w (correctedFill K w) f U ∧ actualAreaReverse K w U f ∧
      (∀ᵐ g ∂w.field K,
        noRectangleCrossing ((correctedFill K w g).map f) ∧ noCrossingIntervals (correctedFill K w g) f) ∧
      (K < 8 → stoppedFilling K w (treeFill K w) ∧
        ∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
      (8 ≤ K → highProjections K w U f ∧ highConclusion K w U f ∧
        (w.filling K → highFill K w =ᵐ[w.field K] graphPath K w)) := by
  sorry

theorem IGBlueprintAudit.iv_1_16_19_reversal (K : ℝ) (w : Word) (hK : narrow K) (hw : w.stoppedProfile K) :
    IGBlueprintAudit.IV1_16_19.RepExists ∧
    IGBlueprintAudit.IV1_16_19.ChoicesExist K w ∧ IGBlueprintAudit.IV1_16_19.ChoicesExist K (w.complement K) ∧
    stoppedFilling K w (treeFill K w) ∧
    (∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K,
      ((treeFill K w g).rev.map exchange) =
        treeFill K (w.complement K) (exchangeSigned K g) := by
  sorry

theorem IGBlueprintAudit.iv_1_16_19_graph (K : ℝ) (hK : 4 < K) :
    intrinsicPlain K (plainFill K) ∧
    (∀ G, intrinsicPlain K G → G =ᵐ[Word.bare.field K] plainFill K) ∧
    (∀ (U : Window) (x y : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
      StripChart f (onSphere U) x y → physicalFilling K .bare (plainFill K) f U) ∧
    (8 ≤ K → wideBlocks K) := by
  sorry
