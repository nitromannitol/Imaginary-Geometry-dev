import IGBlueprint.Lib.N79_1ConRootSide
import IGBlueprint.Lib.N79_1ConContact
import IGBlueprint.Lib.N79_1ConMeetTwo
import IGBlueprint.Lib.N79_1ConPair
import IGBlueprint.Lib.N79_1HitHitMovedRoot
import IGBlueprint.Lib.N79_1HitHitRoot
import IGBlueprint.Lib.N79_1HitFirstRoot
import IGBlueprint.Lib.N79_1HitOneRoot
import IGBlueprint.Lib.N79_1ConTailOf
import IGBlueprint.Lib.N79_1HitReaderRoot
import IGBlueprint.Lib.N79_1HitEdgeLineGlue
import IGBlueprint.Lib.N79_1HitTailRestGlue
import IGBlueprint.Lib.N79_1HitTailAERoot
import IGBlueprint.Lib.N79_1HitStepOpen
import IGBlueprint.Lib.N79_1HitReachOpen
import IGBlueprint.Lib.N79_1HitSepOpen
import IGBlueprint.Lib.N79_1DkmEdg

/-!
# Node 79.1: the contacts of line 2 and the start of the stopped tail, from the parts which are not proved

`contacts_of_open` gives from `HitMoved` and from `MeetOn2New`, `EdgeHeights`, `EdgeSides` the four statements `OldContactStopped`,
`LineContactStopped`, `StartFreeStopped`, `StartHitStopped`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.StartFree

/-- `FirstStart` from the samples, with `PocketSampleFirst` from the pocket lemmas. -/
theorem firstStart_of_open (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hE : EdgeSample p) (hA : ArcTouch p) (hU : PocketUsual) (hT : PocketTransfer p)
    (hUL : PocketUsualLow) (hTL : PocketTransferLow p) (hOL : OneCutLow p) (h1 : LineOneArcT p) (h2 : TouchOrderB p) :
    FirstStart p :=
  firstStart_of p hp hL hE hA
    (pocketSample_of2 p hp (lemmaOB_of p hp (oneCut p hp) hOL (contactGeomB_of p h1 h2)) hU hT hUL hTL)

/-- `TailOfStart` from the contact statement and the statements on the rays which are proved. -/
theorem tailOfStart_of_open (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hR : TailRayedStopped p) (hB : RaysNoBranch p)
    (hN : MeetOn2New p) (hH : EdgeHeights p) (hD : EdgeSides p) : TailOfStart p :=
  tailOfStart_of_two p hR hB (edgesNest_of p hp) (edgeStart_of p hp)
    (meetOn2_of_named p hp hL (IGBlueprint.EdgeSmall79.edgeSmall p hp) hH hD (contactOffMarks p hp) hN)

theorem contacts_of_open (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hR : TailRayedStopped p) (hB : RaysNoBranch p)
    (hN : MeetOn2New p) (hH : EdgeHeights p) (hD : EdgeSides p) (hM : HitMoved p) :
    OldContactStopped p ∧ LineContactStopped p ∧ StartFreeStopped p ∧ StartHitStopped p := by
  have hK : MeetOn2 p :=
    meetOn2_of_named p hp hL (IGBlueprint.EdgeSmall79.edgeSmall p hp) hH hD (contactOffMarks p hp) hN
  have h5b : StartHitStopped p := startHitStopped_of_moved p hM
  have h5a : StartFreeStopped p := startFree_of p hp hL (startHit_of_moved p hp hM)
  have hT : TailAtInnerStopped p := tailAtInnerStopped_of_meet_two p hL hR hB (edgesNest_of p hp)
    (tailBeginsStopped_of p (edgesNest_of p hp) (edgeStart_of p hp) h5a h5b) hK
  refine ⟨?_, ?_, h5a, h5b⟩
  · intro I good s hs K hKg
    filter_upwards [hT I good s hs K hKg] with J e
    intro hm hs' hlaw hsep
    filter_upwards [e hm hs' hlaw hsep] with h r
    intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx _
    exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx
  · intro I good s hs K hKg
    filter_upwards [hT I good s hs K hKg] with J e
    intro hm hs' hlaw hsep
    filter_upwards [e hm hs' hlaw hsep] with h r
    intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx _
    exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH t ht hx

end IGBlueprint.Root79Line2
