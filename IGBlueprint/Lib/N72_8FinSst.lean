import IGBlueprint.Lib.N72_8FinSstAsm
import IGBlueprint.Lib.N72_8FinSstWlk
import IGBlueprint.Lib.N72_8FinSstRim
import IGBlueprint.Lib.N72_7FinEndAbv

/-!
# Node 72.8, `StartStage`, proved

A held stage of a countable family runs through the start of the lap, above the critical weight: `walkFam_of` (the walks of 72.7 as held stages), `rimStep` (the diameter is the old right side)
and `startStage_of_parts`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_8Fin

theorem startStage_of (h : N72_7Fin.AbsBankN) : StartStage := Sst.startStage_of_parts (Sst.walkFam_of h) Sst.rimStep

/-- **A held stage runs through the start of the lap.** -/
theorem startStage : StartStage := startStage_of N72_7Fin.absBankN

end IGBlueprint.Lib.N72_8Fin
