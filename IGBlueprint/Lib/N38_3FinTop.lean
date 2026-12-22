import IGBlueprint.Lib.Stm38_3
import IGBlueprint.S38CircleData
import IGBlueprint.Lib.N38_3Fin
import IGBlueprint.Lib.N38_3FinLow
import IGBlueprint.Lib.N38_3FinUp

/-! # Node 38.3 -/

namespace IGBlueprint.Lib.N38_3Fin

theorem n38_3 : IGBlueprint.Lib.Stm.n38_3 := n38_3_of upCopy lowCopy

end IGBlueprint.Lib.N38_3Fin
