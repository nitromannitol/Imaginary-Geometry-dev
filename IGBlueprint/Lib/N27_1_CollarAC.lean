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
import IGBlueprint.Lib.N27_1_AllSlices
import IGBlueprint.Lib.N27_1_MouthCentre
import IGBlueprint.Lib.N27_1_MouthCompare
import IGBlueprint.Lib.N27_1_MouthCorridor
import IGBlueprint.Lib.N27_1_PlaneStageSource

/-! # Node 27.1, item 9: the collar comparison

Every eligible record lies in one stage slice (`allSlices`). The mouth of the trial is centred there, the
collar is extended to a corridor, and the near field is compared with the wall field. -/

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

section
variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}

/-- Every eligible record lies in one stage slice, on a proper domain and on the plane. -/
theorem allSlices (hk : flowing k) (seven : I7 k) (eight : I8 k)
    (hd : d.valid k) (hp : d.prepared k j p) :
    ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → ∃ n, FieldSlice d k p n r ∧
      located d r (restored n r) ∧ (∀ᵐ x ∂p.R r, follows d k (restored n r) x.2) :=
  allSlices_of hk seven eight hd hp (fun n hu => planeStageSource hk seven eight hd hu n)
end

theorem collarAC {k : ℝ} (hk : flowing k) (seven : I7 k) (eight : I8 k) : I9 k := by
  intro Ω _ d hd j p hp
  filter_upwards [allSlices hk seven eight hd hp] with r hr
  intro hE
  obtain ⟨n,⟨Q,⟨M,hm,he⟩,hdom⟩,hl,hv⟩ := hr hE
  obtain ⟨c,t,f,h⟩ := centreMouth hm hl
  obtain ⟨G,hg⟩ := extendCollar h
  exact ⟨recolour c G, mouthFits hm h rfl hv hg,
    nearComparison hm h (mouthCorridor hm h) hg he hdom⟩

end Items

end IGBlueprint.Lib.N27_1.Q025
