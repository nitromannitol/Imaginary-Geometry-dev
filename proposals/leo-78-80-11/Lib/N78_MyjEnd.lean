import IGBlueprint.Lib.N78_MyjTop
import IGBlueprint.Lib.N78_MueCut

/-! # Node 78.1: `FlowWallStep` is proved -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Myj

/-- **The heights of the word stay on the real line off the curve.** -/
theorem flowWallStep : N78_Mue.FlowWallStep := fun q _ v _ _ hs _ _ hx hb =>
  flow_wall q v hs hx fun h => hb (N42_1Fin.breaks_iff.2 h)

end IGBlueprint.Lib.N78_Myj
