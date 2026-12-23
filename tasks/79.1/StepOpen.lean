import StepRoot
import RestartGrowGlue
import IGBlueprint.Lib.N79_1HitTailRestGlue
import IGBlueprint.Lib.N79_1HitTailAERoot

/-! `StepTransfer` from its four open statements, for good parameters. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut

theorem stepTransfer_of_open (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hC : RestartCut p) (hN : TailNest p) (hS : TailSame p) (hM : StepMeas p) : StepTransfer p :=
  stepTransfer_of p (tailAE_of p (tailRest_proved p hp hL)) (restartGrow_proved p hp) hC hN hS hM hp hL
    fun I good => IGBlueprint.QLines.gaussian_prob p I good.1

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.stepTransfer_of_open
