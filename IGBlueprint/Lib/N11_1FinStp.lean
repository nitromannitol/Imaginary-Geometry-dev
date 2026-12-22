import IGBlueprint.Lib.N11_1FinStpEnd
import IGBlueprint.Lib.N11_1FinStpLan

/-! # Node 11.1: `Step`

Agreement of the two curves in general, from the agreement on an interval of genuine boundary points: the experiments
are restarted at the first landing on another component. The parts are in `N11_1FinStpDefs`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_1FinStp

/-- **(3) Agreement in general.** -/
theorem _root_.IGBlueprint.Lib.N11_1FinDefs.step : IGBlueprint.Lib.N11_1FinDefs.Step :=
  N11_1FinStpEnd.step_of_landing N11_1FinStpLan.landing

end IGBlueprint.Lib.N11_1FinStp
