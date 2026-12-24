import IGBlueprint.Lib.N11_4ArvCov
import IGBlueprint.Lib.N11_4ArvPcs

/-!
# Node 11.4, the arrival at `free` from the four open parts

Proved: A1 `slitStep`, A4 `measStepA`, A7 `cutStepA`, A8 `coverStepA`. Open: A2 `TopStep`, A3 `ChartStepA`, A5 `GateStepA`,
A6 `RoomStepA`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint
namespace Lib.N11_4Arv

/-- The repaired design at `free` from the four open parts. -/
theorem designAt_free_of_four (P2 : TopStep) (P3 : ChartStepA) (P5 : GateStepA) (P6 : RoomStepA) : DesignAt .free :=
  designAt_free_of_steps slitStep P2 P3 measStepA P5 P6 cutStepA coverStepA

/-- The arrival comparison at `free`, with locality, from the four open parts. -/
theorem arrivalAt_free_of_four (P2 : TopStep) (P3 : ChartStepA) (P5 : GateStepA) (P6 : RoomStepA) : ArrivalAt .free :=
  arrivalAt_of_design (designAt_free_of_four P2 P3 P5 P6)

/-- The arrival comparison at `free` from the four open parts. -/
theorem arrivalStmtAt_free_of_four (P2 : TopStep) (P3 : ChartStepA) (P5 : GateStepA) (P6 : RoomStepA) : ArrivalStmtAt .free :=
  arrivalStmtAt_of_design (designAt_free_of_four P2 P3 P5 P6)

end Lib.N11_4Arv
end IGBlueprint
