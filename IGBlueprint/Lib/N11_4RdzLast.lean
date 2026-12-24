import IGBlueprint.Lib.N11_4RdlJoin
import IGBlueprint.Lib.N11_4RdzArr
import IGBlueprint.Lib.N11_4RdzOkp
import IGBlueprint.Lib.N11_4RtwTop
import IGBlueprint.Lib.N11_4RfcFin
import IGBlueprint.Lib.N11_4RdpBox
import IGBlueprint.Lib.N11_4RdpAgr

/-! # Node 11.4: the redrawn chord from its last open parts

`redrawForK_last`: `RedrawFor AdmUsedK`. Open: in the middle `MiddleTrimAt .redraw`, `NearOrd`, `TwinPartB`; in the arrival `GoodStepS`; in the departure `RearStep`.
All other parts are theorems and are put in. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdz
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Gek IGBlueprint.R11w

/-- The departure from `RearStep`. -/
theorem depPartS_last (hR : N11_4Rdp.RearStep) {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) :
    N11_4Rdl.DepPartS AdmUsedK k p := N11_4Rdp.depPartS_of_steps hR N11_4Rdp.agreeStep hk hp h1

/-- The middle from the comparison of the middle, 11.1 near the gates, and the twins. -/
theorem midPartS_last (hM : N11_4Rdm2.MiddleTrimAt .redraw) (hN : N11_4Rdm2.NearOrd) {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid)
    (h1 : p.one = none) (hT : N11_4Rtw.TwinPartB k p AdmUsedK) : N11_4Rdl.MidPartS AdmUsedK k p :=
  N11_4Rtw.midPartS_of hk hp hM hN N11_4Rfc.facFull (okPartB_used hk hp h1) hT

/-- **The redrawn chord from its last open parts.** -/
theorem redrawForK_last (hR : N11_4Rdp.RearStep) (hM : N11_4Rdm2.MiddleTrimAt .redraw) (hN : N11_4Rdm2.NearOrd)
    (hT : ∀ k p, ordinary k → p.valid → p.one = none → N11_4Rtw.TwinPartB k p AdmUsedK)
    (hG : ∀ k p, ordinary k → p.valid → p.one = none → N11_4Rok.GoodStepS k p) : Jn.RedrawFor AdmUsedK :=
  N11_4Rdl.redrawForK_of_three (fun _ _ hk hp h1 => depPartS_last hR hk hp h1) (fun k p hk hp h1 => midPartS_last hM hN hk hp h1 (hT k p hk hp h1))
    fun k p hk hp h1 => arrPartS_last hk hp (hG k p hk hp h1)

end IGBlueprint.Lib.N11_4Rdz
