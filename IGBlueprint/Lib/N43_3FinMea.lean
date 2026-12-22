import IGBlueprint.Lib.N43_3FinMeaI
import IGBlueprint.Lib.N43_3FinVerC
import IGBlueprint.Lib.N43_3FinGapC
import IGBlueprint.Lib.N43_3FinMir
import IGBlueprint.Lib.N43_3FinExc
import IGBlueprint.Lib.N43_3FinCho
import IGBlueprint.Lib.N43_3FinRsm
import IGBlueprint.Lib.N43_3FinRsl

/-!
# Node 43.3: the two arms are measurable functions of the field

`measStep` is `MeasStep` with the steps put in which are proved: the mirrored and the exchanged ray, the slit chart, the chord of
the outgoing word, the mean given the ray and the law in the slit. What stays open is written as hypotheses: the repaired 25.6, 27.6, the
second stage `PositiveStep`, and `ValueStep`. The last one is proved (`Rst.valueStep` in `N43_3FinRstEnd`); that file cannot be
imported here now, because `N43_3FinRstOrd` and `N43_3FinRslLif` both declare `Rst.seg`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_2Fin

/-- **The field in the slit, given the first arc**, from the repaired 25.6 and 27.6. -/
theorem restartStep_of (R : R25.Repaired25_6) (hG : GapStep) (hD : Rst.ValueStep) : RestartStep :=
  Rst.restart_of (vertexStep R) hG slitStep N43_3Fin.chordStep Rst.meanStep hD Rst.lawStep

/-- **The two arms are functions of the field.** -/
theorem measStep (R : R25.Repaired25_6) (h27 : Frozen27_6) (hD : Rst.ValueStep) (hP : PositiveStep) : MeasStep :=
  have hG := gapStep h27
  measStep_from (vertexStep R) hG mirrorStep exchangeStep hP (restartStep_of R hG hD) (frozen43_2 R)

end IGBlueprint.Lib.N43_3Fin
