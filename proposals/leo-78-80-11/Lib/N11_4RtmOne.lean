import IGBlueprint.Lib.N11_4RtmFin
import IGBlueprint.Lib.N11_4RnfTop

/-! # Node 11.4: the redrawn chord from the comparison of the middle alone -/

noncomputable section

namespace IGBlueprint.Lib.N11_4Rtm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.R11w IGBlueprint.Lib.N11_4Gek

/-- **The redrawn chord** from the comparison of the middle. -/
theorem redrawForK_one (hM : N11_4Rdm2.MiddleTrimAtS .redraw) : Jn.RedrawFor AdmUsedK := redrawForK_twoS hM N11_4Rnf.nearOrd

end IGBlueprint.Lib.N11_4Rtm
