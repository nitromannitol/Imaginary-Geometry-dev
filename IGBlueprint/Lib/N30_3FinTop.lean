import IGBlueprint.Lib.Stm30_3
import IGBlueprint.Lib.N30_3FinKern
import IGBlueprint.Lib.N30_2Fin
import IGBlueprint.S30LatticeData

/-!
# Node 30.3 from its three parts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint

/-- The frozen statement from the law at a compact record, the law at a limit, and the joined
entries. -/
theorem n30_3_of_parts (hC : CompactStep) (hL : LimitStep) (hJ : JoinStep) :
    IGBlueprint.Lib.Stm.n30_3 := by
  intro n m Ω _ d P r hf _ ha hc hp hr
  exact assemble hC hL hJ P r (N30_2Fin.n30_2_of P r ⟨hf, Or.inl ha⟩ hc) hf ha hc hp hr

end IGBlueprint.Lib.N30_3Fin
