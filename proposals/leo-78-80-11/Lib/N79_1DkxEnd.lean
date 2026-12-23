import IGBlueprint.Lib.N79_1DkxTch
import IGBlueprint.Lib.N79_1DkxPok

/-!
# Node 79.1, second line: the four contacts with the first line

The four theorems of `Line2Contacts.lean` in their names and words.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Line2Contacts

open IGBlueprint AnnularCut

theorem lineOneArcT (p : PairParameters) (hp : p.good) : LineOneArcT p := Lib.N79_1Dkx.lineOneArcT p hp

theorem touchOrderB (p : PairParameters) (hp : p.good) : TouchOrderB p := Lib.N79_1Dkx.touchOrderB p hp

theorem pocketUsual : PocketUsual := Lib.N79_1Dkx.Pok.pocketUsual

theorem pocketUsualLow : PocketUsualLow := Lib.N79_1Dkx.Pok.pocketUsualLow

end IGBlueprint.Line2Contacts
