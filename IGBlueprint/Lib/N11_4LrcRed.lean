import IGBlueprint.Lib.N11_4LrcLiv
import IGBlueprint.Lib.N11_4LrcMid
import IGBlueprint.Lib.N11_4RtmOne

/-! # Node 11.4: the redrawn chord for labels with room

`redrawForRoom : MiddleTrimAtL .redraw → RedrawFor AdmRoom`: `N11_4Rtm.redrawForK_one` with the room clause. The departure, the arrival and the join
are those of `AdmUsedK`; only the middle asks for room. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.R11w IGBlueprint.Lib.N11_4Gek IGBlueprint.Lib.N11_4Rdl

theorem AdmRoom.redraw {p : Profile} {L : ℝ} {A : Scheme} (h : AdmRoom p L A) : Root11_4R.Admissible p L A := h.kept.used.1.redraw

/-- **The redrawn chord** for labels with room, from the comparison of the middle. -/
theorem redrawForRoom (hM : MiddleTrimAtL .redraw) : Jn.RedrawFor AdmRoom :=
  redrawFor_of_fourL AdmRoom.redraw AdmRoom.roomed
    (fun _ _ hk hp h1 => depPartS_anti AdmRoom.kept (N11_4Rdz.depPartS_last N11_4Rdp.rearStep hk hp h1))
    (fun k p hk hp h1 => midPartSL_anti AdmRoom.kept
      (midPartSL_of hk hp hM N11_4Rnf.nearOrd N11_4Rfc.facFull (N11_4Rdz.okPartB_used hk hp h1) (N11_4Rtw.twinPartB k p AdmUsedK)))
    (fun _ _ hk hp h1 => arrPartS_anti AdmRoom.kept (N11_4Rdz.arrPartS_last hk hp (N11_4Rgd.goodStepS hk hp h1)))
    fun _ _ hk hp h1 => joinPartS AdmRoom.redraw hk hp h1

end IGBlueprint.Lib.N11_4Lrc
