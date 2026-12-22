import IGBlueprint.S27ArrivalData
import IGBlueprint.S25Interior
import IGBlueprint.S22
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N25_6ExitGroundedKernel
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1_SelectLabels
import IGBlueprint.Lib.N27_1_SelectKernel
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.S25Bank
import IGBlueprint.S24Data
import IGBlueprint.Lib.N37_3MushParams
import IGBlueprint.Lib.N27_1_FirstClear
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N27_1_WallStage
import IGBlueprint.Lib.N27_1_FullGround
import IGBlueprint.Lib.N27_1_RecordBanks
import IGBlueprint.Lib.N27_1_RecordTurns
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_WallReady
import IGBlueprint.Lib.N27_1_MatchedObs
import IGBlueprint.Lib.N27_1_CrosscutWindow
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N27_1MarkedExit
import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1Interfaces
import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1Pieces2
import IGBlueprint.Lib.N27_1_CalibratedWall
import IGBlueprint.Lib.N27_1TubeIndex
import IGBlueprint.Lib.N27_1_tip_im_eq_extQ
import IGBlueprint.Lib.N27_1_LiveLift
import IGBlueprint.Lib.N27_1_Atlas
import IGBlueprint.Lib.N27_1_CollarAC
import IGBlueprint.Lib.N27_1_Divergence
import IGBlueprint.Lib.N27_1_MarkedCodes
import IGBlueprint.Lib.N27_1_SectionBound
import IGBlueprint.Lib.N27_1_TerminalTurn
import IGBlueprint.Lib.N27_1_TrialVersions
import IGBlueprint.Lib.N27_1_WallTrials

/-! # Node 27.1: arrivals at the wall and the shrinking trials

The final assembly. The wall trials are the first half (items 1 to 6). The shrinking trials follow from the
collar comparison (item 9), the common codes (item 12), the lower bound of the actual sections (item 14),
the trial versions (item 13) and the divergence of the reference sum (item 15). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

theorem commonMarkedExit : I10 := by
  intro Ω _ P _ h hh p hp V O hV hO S hS hF
  exact Marked.commonMarkedExit hh hp hV hO hS hF

/-- 27.1 with proof. The type is the frozen one of `S27Arrival`. -/
theorem n27_1_strict (k : ℝ) (hk : flowing k) :
    (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧
    ShrinkingTrials k := by
  have two : I2 k := Items.terminalTurn hk
  have seven : I7 k := @Items.exposed k hk @two
  have eight : I8 k := @Items.atlas k hk
  have nine : I9 k := @Items.collarAC k hk @seven @eight
  have eleven : I11 k := @secant k hk @seven @eight
  have twelve : I12 k := @Items.markedCodes k hk @commonMarkedExit @eleven
  have fourteen : I14 k := @Items.sectionBound k hk @nine @twelve
  exact ⟨wallTrials hk, CollarRef.shrinkingTrials_of_sumLowerEv
    (@sumLower k (wallTrials hk) (@Items.trialVersions k hk) @fourteen (@Items.divergence k hk))⟩

end IGBlueprint.Lib.N27_1.Q025
