import IGBlueprint.S18Data
import IGBlueprint.Updates
import IGBlueprint.Lib.N18_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 18.1. Fields in the additive convention, so the counterflow
parameter field in its own oriented strip is the negative. -/
theorem n18_1 (K : ℝ) (hK : narrow K) :
    let k := dual K
    SideChance (adjLaw k (avoid k) (avoid k)) (fun z => (1-z.re)/2) ∧
    SideChance (adjLaw K (crit K) (crit K)) (fun z => 1/2 + (k/4-1/2)*z.re) ∧
    HasStripCoupling k (avoid k) (lp k) (-2*lp k) false ∧
    HasStripCoupling K (crit K) (2*lp k - lam k) (2*lam k) true := by
  exact Lib.N18_1Fin.n18_1 K hK

end IGBlueprint
