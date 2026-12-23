import IGBlueprint.Lib.N78_MriGra
import IGBlueprint.Lib.N78_MspStp

/-!
# Node 78.1, the Markov step: `SeedLineSpec`

All four steps of `seedLineSpec_of_steps` are proved: `graphStep`, `seenProperStep`, `seenLawStep` in `N78_MspStp`, `rayGraphStep` in `N78_MriGra`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mri

/-- **The seed lines are functions of the field**, without hypotheses. -/
theorem seedLineSpec : E3.SeedLineSpec := E3.seedLineSpec_of_steps N78_Msp.graphStep N78_Msp.seenProperStep N78_Msp.seenLawStep rayGraphStep

end IGBlueprint.Lib.N78_Mri
