import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N48_2FinDefs
import IGBlueprint.Lib.N48_3FinAsm

/-!
# Node 48.2 from the projection test

`dev48_2_from`: the statement, from the projection test in the slices (`PrjStep`), 34.4 and 36.2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N48_2Fin

/-- **48.2** from the projection test, 34.4 and 36.2. -/
theorem dev48_2_from (h14 : PrjStep) (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : N48_3Fin.Dev48_2 :=
  fun _ hK => labels_of (markStep h14) labelStep visitStep hitStep h34 hK (N48_3Fin.fill_dev hK.1 h36)

end IGBlueprint.Lib.N48_2Fin
