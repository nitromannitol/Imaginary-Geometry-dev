import IGBlueprint.Lib.N72_7FinFlo
import IGBlueprint.Lib.N72_7FinFloLft
import IGBlueprint.Lib.N72_7FinKfbAsm

/-!
# Node 72.7: `OnceStep` and `FlankB` from the cut alone

`leftStep` (above the critical weight) and `leftC` (at it) are the same theorem `left_ae`. So only the cut is a hypothesis: `CutStep` for `OnceStep`, `Kfb.CutC` for `FlankB`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib

/-- **Part B at the critical weight.** -/
theorem leftC : Kfb.LeftC := fun _ _ hK => left_ae hK (by unfold crit; linarith) (by unfold crit avoid; linarith)

/-- **`OnceStep` from the cut.** -/
theorem onceStep_of_cut (h42 : N72_2Fin.Open42_2L) (hR : N72_3Fin.RootStep) (s1 : CutStep) : Flk.OnceStep :=
  onceStep_of_steps h42 hR s1 leftStep

/-- **`FlankB` from the cut at the critical weight.** -/
theorem flankB_of_cut (h42 : N72_2Fin.Open42_2L) (s2 : Kfb.CutC) : Kfl.FlankB :=
  Kfb.flankB_of h42 s2 leftC

end IGBlueprint.Lib.N72_7Fin.Flo
