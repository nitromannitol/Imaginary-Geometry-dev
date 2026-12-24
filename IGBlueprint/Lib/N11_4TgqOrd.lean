import IGBlueprint.Lib.N11_4TgbOrd
import IGBlueprint.Lib.N11_4TgnSee
import IGBlueprint.Lib.N11_4Tgm
import IGBlueprint.Lib.N11_4Tgl
import IGBlueprint.Lib.N11_4TgkTop

/-! # Node 11.4: the order clause of the alternative chord, from its four proved parts -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tgq
open IGBlueprint IGBlueprint.Lib

/-- **The order step**, without hypotheses. -/
theorem trimAltOrder_redraw : N11_4Tgb.TrimAltOrderStep .redraw :=
  N11_4Tgb.trimAltOrderStep_of_parts N11_4Tgn.trimBankStep N11_4Tgm.trimLaneStep N11_4Tgl.laneAgree N11_4Tgk.laneOrder

end IGBlueprint.Lib.N11_4Tgq
