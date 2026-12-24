import IGBlueprint.Lib.N11_4ShbChn
import IGBlueprint.Lib.N11_4ShbLaw
import IGBlueprint.Lib.N11_4SchFin
import IGBlueprint.Lib.N11_4Shc
import IGBlueprint.Lib.N11_4ShaTop
import IGBlueprint.Lib.N11_4ShdTop
import IGBlueprint.Lib.N11_4SheTop
import IGBlueprint.Lib.N11_4ShkKer
import IGBlueprint.Lib.N11_4ShfAna
import IGBlueprint.Lib.N11_4ShgRul
import IGBlueprint.Lib.N11_4ShhEnd

/-! # Node 11.4, the middle of the two walks: `ChainPart`

`chainPart`: **the middle of a walk is drawn in strokes**, for both walks: all parts of `N11_4ShbChn.chainPart_ofA` are proved. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **All parts of `ChainPart`.** -/
theorem allParts (i : Bool) (k : ℝ) (p : Profile) : AllParts i k p where
  bed := N11_4Shc.bedStep i k p
  ready := N11_4Sha.readyStep i k p
  next := N11_4Shd.nextStep i k p
  first := N11_4Shd.firstStep i k p
  idle := N11_4She.idleStep i k p
  code := N11_4Sch.codeStep
  ker := N11_4Shk.kerStep
  whole := N11_4Shf.wholeStep
  rule := N11_4Shg.ruleStep i k p
  back := N11_4Shh.backStep i k p
  law := lawPartA i k p

/-- **The middle of a walk is drawn in strokes**, both walks. The three hypotheses are those of node 11.4 on the profile and on the level. -/
theorem chainPart {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) :
    N11_4Sdm.ChainPart N11_4Gek.AdmUsedK i k p := chainPart_ofA hk hp h1 (allParts i k p)

end IGBlueprint.Lib.N11_4Shb
