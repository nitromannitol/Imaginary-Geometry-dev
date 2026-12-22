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
import IGBlueprint.Lib.N27_1_AllFinite
import IGBlueprint.Lib.N27_1_FinishCodes
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N27_1_LabelLink
import IGBlueprint.Lib.N27_1_RefKernel

/-! # Node 27.1, item 12: the common codes

The label kernels of the trial and of the reference wall have common marked codes in every good frame.
Assembled from the slice labels, the finite comparison in the frame and the finished codes. -/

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

namespace Items

theorem markedCodes {k : ℝ} (hk : flowing k) (ten : I10) (eleven : I11 k) : I12 k := by
  intro e
  obtain ⟨W, hw⟩ := Transfer.refKernel hk e
  refine ⟨W, hw, ?_⟩
  intro Ω mΩ d hv he j p hp
  subst e
  filter_upwards [Transfer.sliceLabels hk ten hv hp] with r hr
  intro _ c hc
  filter_upwards [Transfer.allFinite hk ten eleven hv hp hw hr hc,
    Transfer.fromFrame hk hv hp hc] with n hn hf
  obtain ⟨V, hV, ht⟩ := hn
  filter_upwards [ht] with x hx
  exact Transfer.finishCodes (u := d.b) hf.1 hV hx d.θ

end Items

end IGBlueprint.Lib.N27_1.Q025
