import IGBlueprint.Lib.N72_3FinRooFoo
import IGBlueprint.Lib.N72_3FinRooRst
import IGBlueprint.Lib.N72_3FinRooRay
import IGBlueprint.Lib.N72_3FinRooGap

/-!
# Node 72.3, `RootStep`: the assembly

Five of the six steps are proved: `rayStep`, `nearStep`, `restStep`, `footStep`, `gapStep`. The step `CfgStep` (deterministic) is a hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin

/-- **`RootStep`** from `CfgStep` and the law of the path in the strip. -/
theorem rootStep_of_strip (h : StripLaw) (hC : CfgStep) : RootStep :=
  rootStep_of_steps h rayStep nearStep hC restStep footStep gapStep

end IGBlueprint.Lib.N72_3Fin.Roo
