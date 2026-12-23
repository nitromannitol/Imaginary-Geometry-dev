import IGBlueprint.Lib.N50_2FinLkl
import IGBlueprint.Lib.N50_2FinLqa
import IGBlueprint.Lib.N50_2FinRes
import IGBlueprint.Lib.N50_2FinDet
import IGBlueprint.Lib.N50_2FinChd
import IGBlueprint.Lib.N50_2FinBst
import IGBlueprint.Lib.N50_2FinSit
import IGBlueprint.Lib.N50_2FinCov

/-!
# Node 50.2: what `LawStep` still needs

`lawStep_of_four`: `LawStep` from the four steps `LaterStep`, `InnerStep`, `InnStep`, `LenStep`; all other steps are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N50_2Fin

/-- **`LawStep` from the four open steps.** -/
theorem lawStep_of_four (h1 : LaterStep) (h2 : InnerStep) (h3 : InnStep) (h4 : LenStep) : LawStep :=
  lawStep_of h1 h2 detStep (kerStep_of' h3 h4 siteStep) bandForm siteStep resStep pathStep covStep

end IGBlueprint.Lib.N50_2Fin
