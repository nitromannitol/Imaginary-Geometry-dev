import IGBlueprint.Lib.N72_8FinHelOne
import IGBlueprint.Lib.N72_8FinHelMir
import IGBlueprint.Lib.N72_8FinGorHel

/-!
# Node 72.8: 72.8, 72.6 and 72.1 from the parts which are open

`MirStep'` (`mirStep'`) and `GoReal'` (`goReal'`) are put in. `Open'` lists the parts of clauses 3 and 4. `n72_8_of_open`: 72.8 from `Open'`, `InnerVisit` and the three parts of 72.7.
`n72_6_of_open`, `n72_1_of_open`: 72.6 and 72.1, with `ShiftStep` and `AnchorStep` for the heights at the landings.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_6Fin (ShiftStep AnchorStep)

/-- The open parts for the clauses 3 and 4. -/
structure Open' : Prop where
  seen : RidOfSeen
  go : GoOfRid
  inner : InnerOpen
  land : LandRid
  start : StartRid
  foot : FootRid
  copy : CopyRid
  crit : CritReal
  real : LandReal

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **72.8** from the ground inputs and the open parts. -/
theorem n72_8_of_open (o : Open') (b : InnerVisit) (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) : Statement :=
  n72_8_of_parts' hs h2 h3 h4 h25 h35 h42 h46 o.seen o.go goReal' mirStep' o.inner b o.land o.start o.foot o.copy o.crit o.real f1 f2 f3

/-- **72.6** from the ground inputs and the open parts. -/
theorem n72_6_of_open (o : Open') (r1 : ShiftStep) (r2 : AnchorStep) : N72_6Fin.Statement :=
  n72_6_of_parts' hs h2 h3 h4 h25 h35 h42 h46 o.seen (goStep'_of o.go goReal') (seamStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.start o.foot o.crit)
    (innerStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.inner o.land o.copy o.real) mirStep' r1 r2

/-- **72.1** from the ground inputs and the open parts. -/
theorem n72_1_of_open (o : Open') (b : InnerVisit) (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) (r1 : ShiftStep) (r2 : AnchorStep) :
    N72_1Fin.Statement :=
  n72_1_of_parts' hs h2 h3 h4 h25 h35 h42 h46 o.seen (goStep'_of o.go goReal') (seamStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.start o.foot o.crit)
    (innerStep'_of (N72_2Fin.legal_of_42 h42) o.seen o.inner o.land o.copy o.real) mirStep' b f1 f2 f3 r1 r2

end IGBlueprint.Lib.N72_8Fin
