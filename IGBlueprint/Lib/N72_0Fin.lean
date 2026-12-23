import IGBlueprint.Lib.N72_0FinAsm
import IGBlueprint.Lib.N72_0FinStp
import IGBlueprint.Lib.N72_2Fin
import IGBlueprint.Lib.N72_3FinRooInp

/-!
# Node 72.0, corrected text (`Stm72_0`): conical bank germs without fusion

All steps are proved. `n72_0_of` has the nodes which are used directly as hypotheses; `n72_0_of_inputs` has the same inputs as 72.3. `germs_of_nodes` and
`germs_of_inputs` give the clause `Germs` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (Stm72_2)

/-- **72.0** from 72.2, 34.2, 53.1, 53.3, 44.3, the splitting lemma of 33.2 and 46.1. -/
theorem n72_0_of (h72 : Stm72_2) (h34 : N34_5Fin.Open34_2) (h1 : N53_1Fin.Corrected) (h3 : N53_3Fin.Corrected) (h44 : N44_3Fin.Statement)
    (hs : N46_2Fin.Split) (h46 : N46_3Fin.Open46_1) : Stm72_0 :=
  assembly h72 (baseStep h72) (germStep h72 fun _ _ hp => Vis.one_mark h34 h1 h3 h44 hs h46 hp) (cutStep h44) shapeStep lateStep

/-- **The clause `Germs` alone.** -/
theorem germs_of_nodes (h72 : Stm72_2) (h34 : N34_5Fin.Open34_2) (h1 : N53_1Fin.Corrected) (h3 : N53_3Fin.Corrected) (h44 : N44_3Fin.Statement)
    (hs : N46_2Fin.Split) (h46 : N46_3Fin.Open46_1) {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) :
    ∀ᵐ x ∂markedLaw p, Germs p x (banks p x) :=
  germs_asm h72 (baseStep h72) (germStep h72 fun _ _ hp => Vis.one_mark h34 h1 h3 h44 hs h46 hp) shapeStep hp hr hc

section Inputs

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **72.0** from the inputs of 72.3. -/
theorem n72_0_of_inputs : Stm72_0 :=
  n72_0_of (N72_2Fin.n72_2_of h42) h2 (N53_1Fin.n53_1_corrected_end hs h2 h3 h4 h35).1 (N53_3Fin.n53_3_all hs h2 h3 h4 h35)
    (N44_3Fin.n44_3_of h25 (N44_2Fin.n44_2_of h25 h35)) hs h46

/-- **The clause `Germs`** from the inputs of 72.3. -/
theorem germs_of_inputs {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) (hc : avoid p.K ≤ p.c) : ∀ᵐ x ∂markedLaw p, Germs p x (banks p x) :=
  germs_of_nodes (N72_2Fin.n72_2_of h42) h2 (N53_1Fin.n53_1_corrected_end hs h2 h3 h4 h35).1 (N53_3Fin.n53_3_all hs h2 h3 h4 h35)
    (N44_3Fin.n44_3_of h25 (N44_2Fin.n44_2_of h25 h35)) hs h46 hp hr hc

end Inputs

end IGBlueprint.Lib.N72_0Fin
