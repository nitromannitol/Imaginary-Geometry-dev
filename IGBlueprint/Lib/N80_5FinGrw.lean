import IGBlueprint.Lib.N80_5FinGrwVer
import IGBlueprint.Lib.N80_5FinLvl

/-!
# Node 80.5, `GrowthVersion`

`growthVersion`: from 79.1 in its frozen words and four pieces of its proof: `Nested`, `DrivenLines` (two lines of one field are nested; a line continues the ray
of the stub), `EdgeBorel`, `GrowthAnalytic`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Root80_5

open IGBlueprint IGBlueprint.Lib

theorem growthVersion (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p)
    (hE : QMeas.EdgeBorel p) (hGA : QMeas.GrowthAnalytic) : GrowthVersion p := by
  intro R hf hR
  exact QMeas.growth_version p hN hD (QMeas.determined p) (fun I hI s hs => ((h79 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 s hs).1)
    (N79_1Lwc.lawCode p) (QMeas.growNullAt p hp hE hGA) R (hR.mono fun z h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩)

end IGBlueprint.Root80_5
