import IGBlueprint.Lib.N49_1FinAsm
import IGBlueprint.Lib.N49_1FinSrt
import IGBlueprint.Lib.N49_1FinMrv
import IGBlueprint.Lib.N49_1FinMap
import IGBlueprint.Lib.N49_1FinMov
import IGBlueprint.Lib.N49_1FinEas
import IGBlueprint.Lib.N49_1FinShf
import IGBlueprint.Lib.N49_1FinBlk
import IGBlueprint.Lib.N36_2FinEnd

/-!
# Node 49.1

`n49_1_of`: the statement `Stm49_1` from the exact statements of 34.2, 34.3, 34.4 and 35.3. They enter only through 36.2
(the graph and its order rule, `SortStep`), and 35.3 also gives the law of the branch. All steps of `N49_1FinDefs` are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)
open IGBlueprint.Lib.N36_2Fin (Open35_3)

/-- The steps of 36.2. -/
theorem steps36 (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : N36_2Fin.Steps :=
  { h3 := h3, h4 := h4, h5 := N34_5Fin.n34_5_top h2 h3 h4, h35 := h35, block := N36_2Fin.blockStep, mark := N36_2Fin.markStep',
    rule := N36_2Fin.ruleStep, order := N36_2Fin.orderStep, chord := N36_2Fin.chordStep, law := N36_2Fin.lawStep, rad := N36_2Fin.radStep,
    fub := N36_2Fin.fubStep, tail := N36_2Fin.poleStep, target := N36_2Fin.targetStep, visit := N36_2Fin.visitStep,
    real := N36_2Fin.realizeStep, field := N36_2Fin.fieldStep, scale := N36_2Fin.scaleStep, phys := N36_2Fin.physStep,
    wide := N36_2Fin.wideStep }

/-- 49.1 from the steps of 36.2. -/
theorem of_steps36 (S : N36_2Fin.Steps) : Stm49_1 :=
  have hs := sortStep S
  have hf := fineStep S.h35
  have hw := wholeStep S.h35
  Steps.repaired
    { sort := hs, fine := hf, markov := markovStep S.h35, move := moveStep hs hf hw, scale := scaleStep, shift := shiftStep,
      chart := chartStep, dom := domStep hf hw, block := blockStep, rmeas := ruleMeas, mmeas := mapMeas hf hw }

/-- **Node 49.1.** Inputs: 34.2, 34.3, 34.4, 35.3. -/
theorem n49_1_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : Stm49_1 :=
  of_steps36 (steps36 h2 h3 h4 h35)

end IGBlueprint.Lib.N49_1Fin
