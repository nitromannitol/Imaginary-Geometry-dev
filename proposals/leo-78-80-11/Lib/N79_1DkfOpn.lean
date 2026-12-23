import IGBlueprint.Lib.N79_1DkfTop
import IGBlueprint.Lib.N79_1FsvEnd
import IGBlueprint.Lib.N79_1FshEnd
import IGBlueprint.Lib.N79_1FslStb
import IGBlueprint.Lib.N79_1FslLin
import IGBlueprint.Lib.N79_1FbiArc
import IGBlueprint.Lib.N79_1FbiBrt
import IGBlueprint.Lib.N79_1FgrRoot
import IGBlueprint.Lib.N79_1FogTop
import IGBlueprint.Lib.N79_1FogeoTop
import IGBlueprint.Lib.N79_1FchEnd
import IGBlueprint.Lib.N79_1FcvAsm
import IGBlueprint.Lib.N79_1Fse
import IGBlueprint.Lib.N79_1FspTop

/-!
# Node 79.1: the second line from its two open parts, and the root

`foreRunStep` has no open input. `foreGapStep_of_two`: `ForeGapStep` from `DiskStep` (text in `N79_1FsvTxt`) and `HeightStep` (text in `N79_1FobTxt`).
`n79_1_of_open`: node 79.1 from these two and the statements of the other group.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Dkf

open N79_1Fsv (DiskStep)
open N79_1Fob (HeightStep)

theorem foreRunStep : N79_1Fog.ForeRunStep := N79_1Fch.foreRunStep_of_two N79_1Fcv.foreCoverStep N79_1Fse.seedSwapStep

/-- **`ForeGapStep`** from the two open parts of the second line. -/
theorem foreGapStep_of_two (h4 : DiskStep) (h : HeightStep) : N79_1Fof.ForeGapStep :=
  N79_1Fog.foreGapStep_of N79_1Fogeo.forePathStep
    (N79_1Fsv.foreFieldStep_of_parts N79_1Fsh.hullStep N79_1Fsp.planeStep h4 N79_1Fsl.stubStep N79_1Fsl.lineStep h N79_1Fbi.arcStep N79_1Fgr.growStep N79_1Fbi.birthStep) foreRunStep

/-- **Node 79.1** from everything which is open today; the text is that of `n79_1_of`, word for word the frozen one. -/
theorem n79_1_of_open (h4 : DiskStep) (h : HeightStep) (hdm : DiscMarkovStep) (hr : RemainderStep) (hf : ∀ b, RemainderFullStep b) (h78 : N78_2) :
    type_of% @(n79_1_of (foreGapStep_of_two h4 h) hdm hr hf h78) := n79_1_of (foreGapStep_of_two h4 h) hdm hr hf h78

end IGBlueprint.Lib.N79_1Dkf
