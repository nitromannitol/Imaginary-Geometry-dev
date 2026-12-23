import IGBlueprint.Lib.N79_1PosFldAsm
import IGBlueprint.Lib.N79_1PosFdc
import IGBlueprint.Lib.N79_1PosFrm
import IGBlueprint.Lib.N79_1PosFsm
import IGBlueprint.Lib.N79_1PosFtm
import IGBlueprint.Lib.N79_1PosIns

/-!
# Step 1a of 79.1: the comparison of the fields, and what follows from it

`fieldStep` from its four parts; `insideStep`, the line and the chord go on together inside the band.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Pos

/-- The fields in the two bands against two independent reference fields. -/
theorem fieldStep : FieldStep :=
  Fld.fieldStep_of Fld.decayStep (Frm.remainderStep Fld.decayStep) Fsm.stripMeanStep Ftm.tubeMeanStep

/-- The line and the chord go on together inside the band. -/
theorem insideStep : InsideStep := insideStep_of fieldStep

end IGBlueprint.Lib.N79_1Pos

