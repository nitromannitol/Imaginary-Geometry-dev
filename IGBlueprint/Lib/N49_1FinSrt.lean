import IGBlueprint.Lib.N49_1FinDefs
import IGBlueprint.Lib.N36_2FinAsm

/-!
# Node 49.1: the graph of 36.2 and its order rule (`SortStep`)

From `N36_2Fin.Steps`, the list of the steps and the open inputs of 36.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

theorem sortStep (S : N36_2Fin.Steps) : SortStep := fun K hK => by
  have h4 : 4 < K := hK.1
  obtain ⟨hi, -⟩ := S.repaired K h4
  obtain ⟨G, hm, hG⟩ := S.exists_graph h4
  have hu := S.unique h4 hG hi.2.1
  refine ⟨hi.1, ?_⟩
  filter_upwards [hu, (S.filling h4 hm hG).2.1] with g e h
  rw [e]; exact h

end IGBlueprint.Lib.N49_1Fin
