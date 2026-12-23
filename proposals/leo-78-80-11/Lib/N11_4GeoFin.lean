import IGBlueprint.Lib.N11_4GeoFam
import IGBlueprint.Lib.N11_4GeoTop

/-!
# Node 11.4: the labels exist

`schemeUsed`, `schemeFix`: `Jn.SchemeFor` for `AdmUsed` (`AdmFix`, and the shield labels are used) and
for `AdmFix`, with no open hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix

theorem schemeUsed : R11w.Jn.SchemeFor AdmUsed := schemeFor_of geomLabels

theorem schemeFix : R11w.Jn.SchemeFor AdmFix := schemeFor_admFix geomLabels

end IGBlueprint.Lib.N11_4Geo
