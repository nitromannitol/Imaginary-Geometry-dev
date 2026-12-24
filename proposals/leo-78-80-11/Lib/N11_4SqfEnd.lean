import IGBlueprint.Lib.N11_4SqfTop
import IGBlueprint.Lib.N11_4SqfEdg
import IGBlueprint.Lib.N11_4SrhTop
import IGBlueprint.Lib.N11_4SriCds

/-! # Node 11.4, the middle of a walk: `RecStep`

`recStep`: with all gates shut the law of the stroke is a Borel function of the records. From `edgeStep`, `N11_4Srh.onceStep` and `N11_4Sri.codeStep`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **`RecStep`.** -/
theorem recStep {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : N11_4Scw.RecStep N11_4Gek.AdmUsedK i k p :=
  recStep_of hk hp h1 (edgeStep hk hp h1) (N11_4Srh.onceStep _ i k p) (N11_4Sri.codeStep hk hp h1)

end IGBlueprint.Lib.N11_4Sqf
