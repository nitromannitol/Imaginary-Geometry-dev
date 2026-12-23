import IGBlueprint.Lib.N72_7FinFloFin
import IGBlueprint.Lib.N72_7FinFlo
import IGBlueprint.Lib.N72_7FinKfd
import IGBlueprint.Lib.N72_7FinFld
import IGBlueprint.Lib.N72_7FinFljAsm
import IGBlueprint.Lib.N72_7FinFlmAsm
import IGBlueprint.Lib.N72_3FinRooAsm
import IGBlueprint.Lib.N72_3FinCfg

/-!
# Node 72.7: `FlankStep` and `FlankB`, proved from the ground inputs
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin

open N72_3Fin.Roo (StripLaw)

theorem rootStep_strip (hL : StripLaw) : N72_3Fin.RootStep := N72_3Fin.Roo.rootStep_of_strip hL N72_3Fin.Cfg.cfgStep

/-- **Above the critical weight the right bank passes the foot once.** -/
theorem flankStep (h42 : N72_2Fin.Open42_2L) (hL : StripLaw) : Fnr.FlankStep :=
  Flk.flankStep_of h42 (rootStep_strip hL) (Fld.denseStep h42) Flk.injStep Flk.markStep (Flo.onceStep_of_cut h42 (rootStep_strip hL) Kfd.cutStep)

/-- **At the critical weight, if the foot is visited before its copy.** -/
theorem flankB (h42 : N72_2Fin.Open42_2L) : Kfl.FlankB := Flo.flankB_of_cut h42 Kfd.cutC

end IGBlueprint.Lib.N72_7Fin
