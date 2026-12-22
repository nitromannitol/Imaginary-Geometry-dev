import IGBlueprint.Lib.N18_1FinFlp
import IGBlueprint.Lib.N18_1FinSwa
import IGBlueprint.Lib.N18_1FinMrk
import IGBlueprint.Lib.N18_1FinAsm

/-!
# Node 18.1: strip side probabilities and coupled field differences

`n18_1` is the frozen statement: `assembly` with `meanLimit` and `meanFlip`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint

/-- **18.1.** Fields in the additive convention, so the counterflow parameter field in its own oriented strip is
the negative. -/
theorem n18_1 (K : ℝ) (hK : narrow K) :
    let k := dual K
    SideChance (adjLaw k (avoid k) (avoid k)) (fun z => (1-z.re)/2) ∧
    SideChance (adjLaw K (crit K) (crit K)) (fun z => 1/2 + (k/4-1/2)*z.re) ∧
    HasStripCoupling k (avoid k) (lp k) (-2*lp k) false ∧
    HasStripCoupling K (crit K) (2*lp k - lam k) (2*lam k) true :=
  assembly (fun _ h => ⟨meanLimit swallowAll markNear h, meanFlip swallowAll markNear h⟩) K hK

end IGBlueprint.Lib.N18_1Fin
