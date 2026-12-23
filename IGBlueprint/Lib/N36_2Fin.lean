import IGBlueprint.Lib.N36_2FinAsm
import IGBlueprint.Lib.N36_2FinOrd
import IGBlueprint.Lib.N36_2FinBlo
import IGBlueprint.Lib.N36_2FinMch
import IGBlueprint.Lib.N36_2FinPol
import IGBlueprint.Lib.N36_2FinChd
import IGBlueprint.Lib.N36_2FinLaw
import IGBlueprint.Lib.N36_2FinTar
import IGBlueprint.Lib.N36_2FinVis
import IGBlueprint.Lib.N36_2FinWid
import IGBlueprint.Lib.N36_2FinFie
import IGBlueprint.Lib.N36_2FinPhy
import IGBlueprint.Lib.N36_2FinRad

/-!
# Node 36.2

`n36_2_of`: the statement `Repaired36_2` from the two steps `FubStep` and `ScaleStep` and the exact statements of 34.3, 34.4, 34.5
and 35.3. All other steps are proved in the imported files.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint.Lib.N34_5Fin (Open34_3 Open34_4)

/-- **Node 36.2.** Open: the steps `FubStep` and `ScaleStep`, and the nodes 34.3, 34.4, 34.5 and 35.3. -/
theorem n36_2_of (fub : FubStep) (scale : ScaleStep) (h3 : Open34_3) (h4 : Open34_4) (h5 : Open34_5) (h35 : Open35_3) :
    Repaired36_2 :=
  Steps.repaired
    { h3 := h3, h4 := h4, h5 := h5, h35 := h35, block := blockStep, mark := markStep', rule := ruleStep, order := orderStep,
      chord := chordStep, law := lawStep, rad := radStep, fub := fub, tail := poleStep, target := targetStep, visit := visitStep,
      real := realizeStep, field := fieldStep, scale := scale, phys := physStep, wide := wideStep }

end IGBlueprint.Lib.N36_2Fin
