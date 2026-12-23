import IGBlueprint.Lib.N72_8FinInnDefs
import IGBlueprint.Lib.N72_8FinStnDefs

/-!
# Node 72.8, `StartRun` from its text with the names opened

`startRaw_iff`: `StartRaw ↔ StartRun`, by definition. `startRaw_of : AbsBankN → StartRaw` is in `N72_8FinStnRaw`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_8Fin.Stn

theorem startRaw_iff : StartRaw ↔ Inn.StartRun := Iff.rfl

/-- **`StartRun` from the opened text.** -/
theorem startRun_of_raw (h : StartRaw) : Inn.StartRun := startRaw_iff.1 h

end IGBlueprint.Lib.N72_8Fin.Stn
