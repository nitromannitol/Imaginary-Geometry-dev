import IGBlueprint.Lib.N79_1ConEnd
import IGBlueprint.Lib.N79_1ConArcTouch
import IGBlueprint.Lib.N79_1DlsBth
import IGBlueprint.Lib.N79_1DmbEnd
import IGBlueprint.Lib.N79_1ConClosingUnique
import IGBlueprint.Lib.N79_1ConFirstStartClosing
import IGBlueprint.Lib.N79_1ConTailCovers
import IGBlueprint.Lib.N79_1HitFirstTransferBad
import IGBlueprint.Lib.N79_1DltTop
import IGBlueprint.Lib.N79_1DluCut
import IGBlueprint.Lib.N79_1DlwTop
import IGBlueprint.Lib.N79_1DlpTop
import IGBlueprint.Lib.N79_1DlmEnd
import IGBlueprint.Lib.N79_1ConEdgeSampleProof
import IGBlueprint.Lib.N79_1ConGoodFacts
import IGBlueprint.Lib.N79_1HitFirstTransferLands
import IGBlueprint.Lib.N79_1SndRestLine
import IGBlueprint.Lib.N79_1HitLowTurnProof
import IGBlueprint.Lib.N79_1ConLine2Bridge
import IGBlueprint.Lib.N79_1ConH78
import IGBlueprint.Lib.N79_1DkxEnd
import IGBlueprint.Lib.N79_1DmCross
import IGBlueprint.Lib.N79_1SndEnd
import IGBlueprint.Lib.N79_1SndRayCarried
import IGBlueprint.Lib.N79_1DkmTop
import IGBlueprint.Lib.N79_1DkwIns

/-!
# Node 79.1: the frozen statement from the parts which are not proved

The hypotheses of `n79_1_of_leaves` are those parts, by name, and nothing else: `N78_2` is supplied by `h78_proved`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkm

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Dkf hiding growsExist linesGiven markov

/-- A statement about each good `p` for which all cuts have their lines. -/
def AtGood (X : PairParameters → Prop) : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → X p

/-- `SecondRemainder` from the parts which are not proved. -/
theorem secondRemainder_of_leaves
    (meetOn2Junction : AtGood Root79Line2.MeetOn2Junction)
    (contactNext : AtGood IGBlueprint.ArcNext.ContactNext)
    (p : PairParameters) (hp : p.good) : Root79Transport.SecondRemainder p := by
  have hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := linesGiven hp
  have h28 : PlaneGraph (.flow p.q 0 0) ∧ ∃ F, PlaneVersion (.flow p.q 0 0) F :=
    ⟨(IGBlueprint.n28_3 p.q 0 0 hp.1 (IGBlueprint.Lib.N79_1.flow_zero hp.1)).2.2.1,
      (IGBlueprint.n28_3 p.q 0 0 hp.1 (IGBlueprint.Lib.N79_1.flow_zero hp.1)).2.2.2.1⟩
  have hQ : Root79Line2.FollowsInside p := Root79Line2.followsInside p
  have hC : Root79Line2.RayCarriedRead p := Root79Line2.rayCarriedRead_of p hp hL h28.1
  have hg : Root79Transport.GrowSome p := fun I hI hs s hsm => ⟨_, (hL I hI hs).2.2.2.2.2 s hsm⟩
  have hM : IGBlueprint.StartFree.HitMoved p := Root79Line2.hitMoved_of_pieces p (Root79Transport.fiber p) hg
    (Root79Line2.firstStart_of_open p hp hL (Root79Line2.edgeSample p hp) (Root79Line2.arcTouch_of p hp (contactNext p hp hL)) IGBlueprint.Line2Contacts.pocketUsual (IGBlueprint.Lib.N79_1Dlp.pocketTransfer p hp hL)
      IGBlueprint.Line2Contacts.pocketUsualLow (IGBlueprint.Lib.N79_1Dlp.pocketTransferLow p hp hL) (IGBlueprint.Lib.N79_1Dmb.oneCutLow p hp) (IGBlueprint.Line2Contacts.lineOneArcT p hp) (IGBlueprint.Line2Contacts.touchOrderB p hp))
    (Root79Line2.tailOfStart_of_open p hp hL
      (Root79Line2.tailRayedStopped_of p (Root79Line2.fineRaysStopped_of p hp hQ) hC)
      (Root79Line2.raysNoBranch_of p hp h28 @IGBlueprint.n27_5) (Root79Line2.meetOn2New_of_cases p (Root79Line2.meetOn2Line_of_line2Meet p (IGBlueprint.Line2Meet.meetOn2Line p hp))
      (meetOn2Junction p hp hL)) (IGBlueprint.Lib.N79_1Dlw.edgeHeights p)
      (IGBlueprint.Lib.N79_1Dlw.edgeSides p)) (Root79Line2.readerExists_of p hg (Root79Line2.edgeLineBorel_proved p hp)) (Root79Line2.firstTransfer_of_parts p (Root79Line2.goodLines_of p hp) (Root79Line2.goodLevel_of p hp) Root79Line2.closingUnique
      (Root79Line2.firstStartClosing p hp) (Root79Line2.tailCovers p hp) (Root79Line2.landsFibre p hp) (Root79Line2.badNull p hp)) (IGBlueprint.Lib.N79_1Dls.stepTransfer_of_two p hp hL (IGBlueprint.Lib.N79_1Dlu.restartCut p hp hL)
      (IGBlueprint.Lib.N79_1Dlt.stepMeas p hp hL))
    (Root79Line2.tailAE_of p (Root79Line2.tailRest_proved p hp hL)) (Root79Line2.reachAll_of_reach p (Root79Line2.sepLevels_of_n80_1 p hp) hg (nested p hp) (drivenLines p hp)
      (IGBlueprint.Root79Rest.restLineAE p hp))
  have hF := Root79Line2.contacts_of_open p hp hL
    (Root79Line2.tailRayedStopped_of p (Root79Line2.fineRaysStopped_of p hp hQ) hC)
    (Root79Line2.raysNoBranch_of p hp h28 @IGBlueprint.n27_5) (Root79Line2.meetOn2New_of_cases p (Root79Line2.meetOn2Line_of_line2Meet p (IGBlueprint.Line2Meet.meetOn2Line p hp))
      (meetOn2Junction p hp hL)) (IGBlueprint.Lib.N79_1Dlw.edgeHeights p) (IGBlueprint.Lib.N79_1Dlw.edgeSides p) hM
  exact Root79Line2.secondRemainder_of_open p hp hL
    ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩

theorem n79_1_of_leaves
    (meetOn2Junction : AtGood Root79Line2.MeetOn2Junction)
    (contactNext : AtGood IGBlueprint.ArcNext.ContactNext)
    (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s := by
  have h78 : N78_2 := h78_proved
  have hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p := linesGiven hp
  have hR : ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → I.twoRules p (I.selected p) := N79_1.crossing_rules p hp hL
  have h2 : Root79Transport.SecondRemainder p := secondRemainder_of_leaves meetOn2Junction contactNext p hp
  have hT : Root79Transport.Transport p := Root79Transport.transport p (fun I hI hs s hsm => ⟨_, (hL I hI hs).2.2.2.2.2 s hsm⟩) (nested p hp) (drivenLines p hp) (remainderStep p hp hL)
    N79_1Gwg.growGrow (Root79Transport.crossCarries_of_three p hp hL (N79_1.orderedReceived p hp hL) (remainderFull_first p hp hL) h2)
  exact ⟨(hL I hI hs).1, fun A hA => graphsUniqueAe hp hI hs hA (hL I hI hs).1, N79_1.crossing_positive p hp hL I hI hs hm, hR I hI hs hm,
    fun R h => h78 I p hp hI hs hm R _ h (hR I hI hs hm), given_of hR h78 hp,
    QMeas.growthMeasurable_of p hp (nested p hp) (fun I hI _ => graphsUnique p I hp hI) (drivenLines p hp) fun I hI hs => ⟨(hL I hI hs).1, (hL I hI hs).2.2.2.2.2⟩,
    fun s hsm => ⟨(hL I hI hs).2.2.2.2.2 s hsm, restarts_of hp hL hT hI hs hm hsm, growsAlong_of (hL I hI hs) hI hsm⟩⟩

end IGBlueprint.Lib.N79_1Dkm

#print axioms IGBlueprint.Lib.N79_1Dkm.secondRemainder_of_leaves
#print axioms IGBlueprint.Lib.N79_1Dkm.n79_1_of_leaves
