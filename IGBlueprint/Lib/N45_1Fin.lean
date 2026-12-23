import IGBlueprint.Lib.N34_5FinDiaS
import IGBlueprint.Lib.N34_5FinDri
import IGBlueprint.Lib.N34_5FinRad
import IGBlueprint.Lib.N45_1FinClock
import IGBlueprint.Lib.N45_1FinGen
import IGBlueprint.Lib.N45_1FinPast
import IGBlueprint.Lib.N45_1FinOpen
import IGBlueprint.Lib.N45_1FinBound

/-! # Node 45.1: radial driver and lifted separator

The log conformal radius of the lifted inward path is a clock. There is a unique lifted driver, and it is read from the past. If the end
is open or the case is bounded, there is a unique lifted separator, and it is read from the past. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib.N34_5Fin

/-- **Node 45.1, radial driver and lifted separator.** -/
theorem n45_1 (d : InwardLift) (hd : d.valid) :
    d.clock ∧ (∃! w, d.drives w) ∧
      ∀ w, d.drives w → d.readFromPast w ∧
        (d.openEnd ∨ d.boundedCase w → ∃! v, d.separator w v) :=
  frozen_of radStep diamStep driveStep clockStep growthStep tipStep liftStep pastStep openStep boundStep sepPastStep d hd

end IGBlueprint.Lib.N45_1Fin
