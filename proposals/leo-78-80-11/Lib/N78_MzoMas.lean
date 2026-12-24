import IGBlueprint.Lib.N78_MzoEnd
import IGBlueprint.Lib.N78_MzkFar

/-! # Node 78.1: `CxMass` without hypotheses, from `farStep` -/

namespace IGBlueprint.Lib.N78_Mzo

/-- **`CxMass`.** -/
theorem cxMass : IGBlueprint.E3.CxMass := IGBlueprint.E3.cxMass_ofFar farStep

end IGBlueprint.Lib.N78_Mzo
