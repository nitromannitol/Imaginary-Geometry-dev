import IGBlueprint.Lib.N11_4RdzLast
import IGBlueprint.Lib.N11_4RdpFin
import IGBlueprint.Lib.N11_4RgdTop

/-! # Node 11.4: the redrawn chord from its middle

`redrawForK_two`: the density of the redrawing, for the labels `AdmUsedK`, from the middle comparison with trimmed records and the two statements
`NearOrd` and `TwinPartB` about the middle. The departure and the arrival are proved. -/

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdz
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.R11w IGBlueprint.Lib.N11_4Gek

/-- **The redrawn chord from its middle.** -/
theorem redrawForK_two (hM : N11_4Rdm2.MiddleTrimAt .redraw) (hN : N11_4Rdm2.NearOrd)
    (hT : ∀ k p, ordinary k → p.valid → p.one = none → N11_4Rtw.TwinPartB k p AdmUsedK) : Jn.RedrawFor AdmUsedK :=
  redrawForK_last N11_4Rdp.rearStep hM hN hT fun _ _ hk hp h1 => N11_4Rgd.goodStepS hk hp h1

end IGBlueprint.Lib.N11_4Rdz
