import IGBlueprint.Lib.N11_4RtmTop
import IGBlueprint.Lib.N11_4RdzTwo
import IGBlueprint.Lib.N11_4Rtw

/-! # Node 11.4: the redrawn chord from the middle comparison for flanks which are simple half chords

`redrawForK_twoS`: `RedrawFor AdmUsedK`. Open: `MiddleTrimAtS .redraw` and `NearOrd`. -/

noncomputable section

namespace IGBlueprint.Lib.N11_4Rtm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.R11w IGBlueprint.Lib.N11_4Gek

/-- **The redrawn chord** from the comparison of the middle, for flanks which are simple half chords, and 11.1 near the gates. -/
theorem redrawForK_twoS (hM : N11_4Rdm2.MiddleTrimAtS .redraw) (hN : N11_4Rdm2.NearOrd) : Jn.RedrawFor AdmUsedK :=
  N11_4Rdl.redrawForK_of_three (fun _ _ hk hp h1 => N11_4Rdz.depPartS_last N11_4Rdp.rearStep hk hp h1)
    (fun k p hk hp h1 => midPartS_of hk hp hM hN N11_4Rfc.facFull (N11_4Rdz.okPartB_used hk hp h1) (N11_4Rtw.twinPartB k p AdmUsedK))
    fun _ _ hk hp h1 => N11_4Rdz.arrPartS_last hk hp (N11_4Rgd.goodStepS hk hp h1)

end IGBlueprint.Lib.N11_4Rtm
