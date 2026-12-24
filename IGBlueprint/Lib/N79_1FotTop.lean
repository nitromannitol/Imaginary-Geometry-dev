import IGBlueprint.Lib.N79_1FotAsm
import IGBlueprint.Lib.N79_1FotStp
import IGBlueprint.Lib.N79_1Fodr
import IGBlueprint.Lib.N79_1Foe2

/-!
# Node 79.1, second line: `ForePathStep` from the curve alone
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint.Lib.N79_1Foa

/-- **`ForePathStep` rests on `GeoStepL` only.** -/
theorem forePathStep_of_geo (h : GeoStepL) : IGBlueprint.Lib.N79_1Fog.ForePathStep :=
  forePathStep_of_late h N79_1Fodr.driveStep thinStepL N79_1Foe2.edgeStep flowMeasStep

end IGBlueprint.Lib.N79_1Fot
