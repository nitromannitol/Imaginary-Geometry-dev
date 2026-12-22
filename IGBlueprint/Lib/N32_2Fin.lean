import IGBlueprint.Lib.Stm32_2
import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N32_2FinGap
import IGBlueprint.Lib.N32_2FinFill
import IGBlueprint.Lib.N32_2FinNull
import IGBlueprint.Lib.N32_2FinExt

/-!
# Node 32.2: the plane contour parametrized by area

`n32_2_of`: the frozen statement from the five steps of `N32_2FinDefs` which are proved in other files: `LineStep`, `ClockStep`,
`ReadStep`, `LawStep` and `AreaStep`. It is conditional on them. The other five steps are proved here (`gapStep`, `fillStep`,
`nullStep`, `orderStep`, `extStep`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N32_2Fin

/-- **Node 32.2, from five steps.** The conclusion is the frozen statement. -/
theorem n32_2_of (lineStep : LineStep) (clockStep : ClockStep) (readStep : ReadStep) (lawStep : LawStep)
    (areaStep : AreaStep) : IGBlueprint.Lib.Stm.n32_2 :=
  n32_2_asm gapStep lineStep fillStep clockStep nullStep areaStep orderStep readStep extStep lawStep

end IGBlueprint.Lib.N32_2Fin
