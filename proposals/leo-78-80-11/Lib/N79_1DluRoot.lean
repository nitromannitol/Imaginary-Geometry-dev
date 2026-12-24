import IGBlueprint.Lib.N79_1DlsRoot
import IGBlueprint.Lib.N79_1DluCut

/-!
# Node 79.1: `n79_1_of_leaves` without `RestartCut`, `TailNest` and `TailSame`

Of the step `StepTransfer` only `StepMeas` is left (`stepTransfer_of_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkm

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Dkf hiding growsExist linesGiven markov

/-- `StepTransfer` from its one open statement, for good parameters. -/
theorem stepTransfer_of_meas (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hM : Root79Line2.StepMeas p) : Root79Line2.StepTransfer p :=
  IGBlueprint.Lib.N79_1Dls.stepTransfer_of_two p hp hL (IGBlueprint.Lib.N79_1Dlu.restartCut p hp hL) hM

/-- `n79_1_of_leaves` without the statements `RestartCut`, `TailNest` and `TailSame`. -/
theorem n79_1_of_leaves_dlu
    (meetOn2Line : AtGood IGBlueprint.Line2Meet.MeetOn2Line)
    (meetOn2Junction : AtGood Root79Line2.MeetOn2Junction)
    (edgeHeights : AtGood Root79Line2.EdgeHeights)
    (edgeSides : AtGood Root79Line2.EdgeSides)
    (edgeSample : AtGood Root79Line2.EdgeSample)
    (arcTouch : AtGood Root79Line2.ArcTouch)
    (pocketTransfer : AtGood Root79Line2.PocketTransfer)
    (pocketTransferLow : AtGood Root79Line2.PocketTransferLow)
    (oneCutLow : AtGood Root79Line2.OneCutLow)
    (firstTransfer : AtGood Root79Line2.FirstTransfer)
    (stepMeas : AtGood Root79Line2.StepMeas)
    (restLineAE : AtGood IGBlueprint.Root79Reach.RestLineAE)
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
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s :=
  n79_1_of_leaves_dls meetOn2Line meetOn2Junction edgeHeights edgeSides edgeSample arcTouch pocketTransfer pocketTransferLow oneCutLow
    firstTransfer (fun p hp hL => IGBlueprint.Lib.N79_1Dlu.restartCut p hp hL) stepMeas restLineAE p I hp hI hs hm

end IGBlueprint.Lib.N79_1Dkm
