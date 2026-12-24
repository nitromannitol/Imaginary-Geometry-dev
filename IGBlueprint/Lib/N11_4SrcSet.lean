import IGBlueprint.Lib.N11_4Src
import IGBlueprint.Lib.N11_4SrgJoin
import IGBlueprint.Lib.N11_4SreTop
import IGBlueprint.Lib.N11_4SrfTop

/-! # Node 11.4, the middle of a walk: `SetStepA`, the sets and the arcs at the first end

The join of the seven parts: A1 `hullStepA`, A2 `keyStepA`, A3 `siteStepA`, A4 `heldStepA`, A5 `orderStep₀`,
A6 `orderStepBox`, A7 `orderStepFree`. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Src
open IGBlueprint IGBlueprint.Lib

/-- **`SetStepA`.** -/
theorem setStepA {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} : N11_4Sqg.SetStepA Adm i k p :=
  N11_4Srg.setStepA_rest siteStepA N11_4Sre.orderStep₀ N11_4Srf.orderStepBox

end IGBlueprint.Lib.N11_4Src
