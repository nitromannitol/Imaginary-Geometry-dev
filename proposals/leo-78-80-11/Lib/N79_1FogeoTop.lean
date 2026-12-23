import IGBlueprint.Lib.N79_1FogeoEnd
import IGBlueprint.Lib.N79_1FotTop

/-!
# Node 79.1, second line: `ForePathStep`
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Fogeo

/-- **`ForePathStep`, with nothing open.** -/
theorem forePathStep : IGBlueprint.Lib.N79_1Fog.ForePathStep := N79_1Fot.forePathStep_of_geo geoStepL

end IGBlueprint.Lib.N79_1Fogeo
