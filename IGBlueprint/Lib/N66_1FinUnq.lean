import IGBlueprint.Lib.N66_1FinDefs
import IGBlueprint.Lib.N57_2FinUnq

/-!
# Node 66.1: the proper banks are unique

Both pairs enclose the one lift `fullLift`, so they have the same closed band; the closed band determines the banks (57.2).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **The proper banks are unique.** -/
theorem uniqueStep : UniqueStep := by
  intro K w u g Z Z' _ h h'
  have hst : (fullLift K w u g).start = pole := h.1.2.1
  have e := h.2.2.2.2.1
  have e' := h'.2.2.2.2.1
  exact N57_2Fin.banks_eq e.1 e'.1 rfl rfl hst (e.2.1.trans e'.2.1.symm)

end IGBlueprint.Lib.N66_1Fin
