import IGBlueprint.Lib.N72_6FinPtB
import IGBlueprint.Lib.N72_6FinCelAsm
import IGBlueprint.Lib.N72_6FinCrt
import IGBlueprint.Lib.N72_6FinFib
import IGBlueprint.Lib.N72_6FinWlkRea
import IGBlueprint.Lib.N72_6FinGraK
import IGBlueprint.Lib.N72_6FinRgh
import IGBlueprint.Lib.N72_6FinPstC
import IGBlueprint.Lib.N72_6FinBnk
import IGBlueprint.Lib.N72_6FinJoiC
import IGBlueprint.Lib.N72_6FinMeaI
import IGBlueprint.Lib.N72_6FinLcl
import IGBlueprint.Lib.N72_8FinKnw

/-!
# Node 72.6: the assembly

`n72_6_of`: **72.6** from the ground inputs of 72.3, `ClearAt` (node 72.5) and the exit clause of 72.8.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)

/-- **72.6** from the ground inputs, `ClearAt` and `ExitClause`. -/
theorem n72_6_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (hQ : ∀ p, Fit p → ClearAt p) (hE : ∀ p, Fit p → N72_8Fin.ExitClause p) : Statement :=
  statement_of_parts hs h2 h3 h4 h25 h35 h42 h46 (N72_8Fin.measStep_of_inputs hs h2 h3 h4 h25 h35 h42 h46)
    (fun p hp hZ => Lcl.around_of hp.1 (N72_3Fin.low hp) (N72_8Fin.shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp.1 hp.2.1) hZ (hE p hp))
    (cellStep hs h2 h3 h4 h25 h35 h42 h46) (readStep_of_clearAt hs h2 h3 h4 h25 h35 h42 h46 hQ) fibreStep
    (Gra.graphStep_of_five hs h2 h3 h4 h25 h35 h42 h46 Gra.roughStep Gra.pastStep bankStep Gra.joinStep Mea.meanStep)
    (critStep hs h2 h3 h4 h25 h35 h42 h46)

end IGBlueprint.Lib.N72_6Fin
