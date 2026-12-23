import IGBlueprint.Lib.N11_4RdzTwo
import IGBlueprint.Lib.N11_4Rtw

/-! # Node 11.4: the redrawn chord without the part `TwinPart`

`redrawForK_of_mid`: `N11_4Rdz.redrawForK_two` with `twinPartB` put in. Open: the middle comparison with trimmed records, and `NearOrd`. -/

noncomputable section

namespace IGBlueprint.Lib.N11_4Rtw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.R11w IGBlueprint.Lib.N11_4Gek

/-- **The redrawn chord** from the comparison of the middle and 11.1 near the gates. -/
theorem redrawForK_of_mid (hM : N11_4Rdm2.MiddleTrimAt .redraw) (hN : N11_4Rdm2.NearOrd) : Jn.RedrawFor AdmUsedK :=
  N11_4Rdz.redrawForK_two hM hN fun k p _ _ _ => twinPartB k p AdmUsedK

end IGBlueprint.Lib.N11_4Rtw
