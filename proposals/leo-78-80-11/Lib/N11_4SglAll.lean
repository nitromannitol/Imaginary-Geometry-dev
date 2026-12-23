import IGBlueprint.Lib.N11_4SgcAll
import IGBlueprint.Lib.N11_4SglLaw

/-! # Node 11.4, the walk side: `GoodStepW`

All six parts of `N11_4SdgDefs` are proved (`LawStep` and `CodeStep` with one more hypothesis each); so `GoodStepW` holds. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda

/-- **`GoodStepW`.** -/
theorem goodStepW_all {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : GoodStepW i k p :=
  N11_4Sgc.goodStepW_last hk hp h1 lawStepP

end IGBlueprint.Lib.N11_4Sgl
