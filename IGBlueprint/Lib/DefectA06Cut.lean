import IGBlueprint.S26CounterexampleData
import IGBlueprint.S53DualData
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N5_2FinU

/-!
# The constant curve

The trace and the start of a constant curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.DefectA06

theorem trace_const (q : Sph) : (Curve.const q).trace = {q} := by
  have h := N5_2Fin.run_const (q := q) (F := fun _ => q) fun _ => rfl
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · rintro _ rfl
    exact ⟨0, by simp, h 0 (by simp)⟩

theorem start_const (q : Sph) : (Curve.const q).start = q :=
  N5_2Fin.run_const (q := q) (F := fun _ => q) (fun _ => rfl) 0 (by simp)

end IGBlueprint.Lib.DefectA06
