import IGBlueprint.Lib.N11_4Srj
import IGBlueprint.Lib.N11_4Ssb

/-! # Node 11.4, the middle of a walk: `RestStep`, `PocketStepW` and `SeenPart` for the schemes of the theorem -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Srj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssn

/-- **`RestStep`.** -/
theorem restStep (i : Bool) (k : ℝ) (p : Profile) : RestStep N11_4Gek.AdmUsedK i k p := restStep_used afterStep i k p

/-- **`PocketStepW`.** -/
theorem pocketStepW (i : Bool) (k : ℝ) (p : Profile) : PocketStepW N11_4Gek.AdmUsedK i k p := pocketStepW_rest_used (restStep i k p)

/-- **What is seen from the gates.** -/
theorem seenPart (i : Bool) (k : ℝ) (p : Profile) : SeenPart N11_4Gek.AdmUsedK i k p := seenPart_after afterStep i k p

end IGBlueprint.Lib.N11_4Srj
