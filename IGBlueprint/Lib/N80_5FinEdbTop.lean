import IGBlueprint.Lib.N80_5FinEdb
import IGBlueprint.Lib.N80_5FinGan
import IGBlueprint.Lib.N80_5FinGrw

/-!
# Node 80.5, `GrowthVersion` and `GrowNull` without the measurability pieces

`EdgeBorel` is `QMeas.edgeBorel` and `GrowthAnalytic` is `QMeas.growthAnalytic`. `growthVersion` is left with 79.1 in its frozen words, `Nested` and `DrivenLines`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.QMeas

theorem growNullAt_good {p : PairParameters} (hp : p.good) : GrowNullAt p := growNullAt p hp (edgeBorel hp) growthAnalytic

end IGBlueprint.QMeas

namespace IGBlueprint.Root80_5

/-- **The grown cut is a Borel function of the cut, the level and the coded field**, from 79.1, `Nested` and `DrivenLines`. -/
theorem growthVersion_of_lines (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) : GrowthVersion p :=
  growthVersion p hp h79 hN hD (QMeas.edgeBorel hp) QMeas.growthAnalytic

end IGBlueprint.Root80_5
