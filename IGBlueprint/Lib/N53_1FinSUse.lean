import IGBlueprint.Lib.N53_1FinSHst
import IGBlueprint.Lib.N53_1FinSTop
import IGBlueprint.Lib.N53_1FinConCll

/-!
# Node 53.1, `SideStep` for the walls first, from 34.4

`hostStepT`: the host input of 'N53_1FinConHot', from the open node 34.4. **`sideTwo`**: `SideTwo` from 34.4, by `cellTwo_of` and `sideTwo_of`.
`SideStep` itself then needs only the change of the order of the two "for almost every" (`SideTwo → SideStep`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N53_1Fin

theorem hostStepT (h4 : N34_5Fin.Open34_4) : HostStepT := hostStepRS h4

/-- **`SideStep` with the walls first.** -/
theorem sideTwo (h4 : N34_5Fin.Open34_4) : SideTwo := sideTwo_of (cellTwo_of (hostStepT h4))

end IGBlueprint.Lib.N53_1Fin
