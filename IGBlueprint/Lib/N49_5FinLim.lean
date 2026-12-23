import IGBlueprint.Lib.N49_5FinDefs
import IGBlueprint.Lib.N57_2FinUnq
import IGBlueprint.Lib.N49_5FinLmg

/-!
# Node 49.5: `LimStep` and `UniqStep`

The space of curves is a metric space with the distance `fd`, so limits of measurable curves are measurable. The closed band of a lift is the
filled lift, and the closed band determines the two banks (57.2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib

theorem limStep : LimStep := fun _ _ _ hc h => lim_meas hc h

theorem uniqStep : UniqStep := by
  intro K w u g Z Z' h h'
  obtain ⟨h1, -, -, -, h2⟩ := h
  obtain ⟨-, -, -, -, h2'⟩ := h'
  exact N57_2Fin.banks_eq h2.1.1 h2'.1.1 rfl rfl h1.2.1 (h2.1.2.1.trans h2'.1.2.1.symm)

end IGBlueprint.Lib.N49_5Fin
