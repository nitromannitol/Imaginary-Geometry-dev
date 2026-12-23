import IGBlueprint.Lib.N72_6FinReaAsm
import IGBlueprint.Lib.N72_6FinPtB

/-!
# Node 72.6, `ReadStep` from the ground inputs of 72.3 and the four open pieces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)

/-- `readStep_of_clear`, where the shape of the banks comes from the first half of 72.6. -/
theorem readStep_of_inputs (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (hW : WalkStep) (hK : CarryStep) (hG : GenStep) (hQ : ∀ p, Fit p → ClearAt p) : ReadStep := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hO := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hRo := N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep
  exact readStep_of_clear hW hK hG (fun p hp => (seamed (N72_2Fin.legal_of_42 h42) N72_3Fin.used72 hO hRo p hp).mono fun x hx => hx.1) hQ

end IGBlueprint.Lib.N72_6Fin
