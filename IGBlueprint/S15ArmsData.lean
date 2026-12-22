import IGBlueprint.Arms

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def stripGraphPair (k z : ℝ) (h : Fld UnitHeight) : Arms :=
  let a := stripFlow k z h
  let f := fun x : ℂ => (z : ℂ) + Complex.log (1+x)/π
  let h₀ := pullAdd hWin f (fun x => chi k * (π/2 + (1+x).arg)) h
  let h₁ := (incident a (-1)).inPocket k h₀
  let h₂ := pullAdd hWin (fun x => -x⁻¹) (fun x => 2 * chi k * x.arg) h₁
  (a,(graphPath k (incoming k a) h₂).map (incomingChart a))

end IGBlueprint
