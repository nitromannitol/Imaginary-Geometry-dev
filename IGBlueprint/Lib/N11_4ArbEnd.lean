import IGBlueprint.Lib.N11_4ArbRoot
import IGBlueprint.Lib.N11_4Awc

/-! # Node 11.4: the arrival comparison, without hypotheses

`arrivalLocalH`: the comparison at every shape, for the chords whose path stays in the closed half plane. -/

noncomputable section

namespace IGBlueprint.Lib.N11_4Arb

/-- The arrival comparison. -/
theorem arrivalLocalH : ArrivalLocalStmtH := arrivalLocalH_of_partsB N11_4Awc.chartStepC

end IGBlueprint.Lib.N11_4Arb
