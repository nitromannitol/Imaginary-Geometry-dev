import IGBlueprint.Lib.N79_1FsvTop
import IGBlueprint.Lib.N79_1FsvBas
import IGBlueprint.Lib.N79_1FsvClk

/-!
# Node 79.1, second line: `SurveyStep` from its five open parts

`BaseStep` and `ClockStep` are theorems. `HeightStep`, `ArcStep`, `GrowStep`, `BirthStep` are the other parts of `ForeFieldStep`, needed there anyway.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint.Lib.N79_1Fob

theorem surveyStep_of_parts (h2 : HullStep) (h3 : PlaneStep) (h4 : DiskStep) (h5 : StubStep) (h6 : LineStep)
    (g1 : HeightStep) (g2 : ArcStep) (g3 : GrowStep) (g4 : BirthStep) : SurveyStep :=
  surveyStep_of baseStep h2 h3 h4 h5 h6 clockStep g1 g2 g3 g4

/-- `ForeFieldStep` from the parts which are open on 12-23; `startStep` is proved. -/
theorem foreFieldStep_of_parts (h2 : HullStep) (h3 : PlaneStep) (h4 : DiskStep) (h5 : StubStep) (h6 : LineStep)
    (g1 : HeightStep) (g2 : ArcStep) (g3 : GrowStep) (g4 : BirthStep) : N79_1Fog.ForeFieldStep :=
  foreFieldStep_of N79_1Fst.startStep (surveyStep_of_parts h2 h3 h4 h5 h6 g1 g2 g3 g4) g1 g2 g3 g4

end IGBlueprint.Lib.N79_1Fsv
