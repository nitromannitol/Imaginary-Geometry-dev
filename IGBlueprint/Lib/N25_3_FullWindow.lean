import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N30_2ContainmentEvent

/-! 25.3: the full window is a measurable event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem FullWindow (U : Window) : MeasurableSet {V : Window | V = U} := by
  have e : {V : Window | V = U} =
      {V : Window | V ≤ U} ∩ {V : Window | points U \ points V ⊆ (∅ : Set ℂ)} := by
    ext V
    simp only [mem_setOf_eq, mem_inter_iff, subset_empty_iff, sdiff_eq_empty]
    exact ⟨fun h => h ▸ ⟨le_rfl, subset_rfl⟩, fun h => le_antisymm h.1 h.2⟩
  rw [e]
  exact (N25_1.measurableSet_le_window U).inter
    (N30_2ContainmentEvent.measurableSet_wall_subset_open U isOpen_empty)

end IGBlueprint.Lib.N25_3
