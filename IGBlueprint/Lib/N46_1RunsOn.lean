import IGBlueprint.OccupiedStrip

/-! Node 46.1: what it means that an arm runs in the end along a sheet of the lower wall. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The arm `a` runs in the end forward along the sheet `n` of the lower wall. -/
def RunsOn (p : Seed) (d : Walls) (a : OffRay) (n : ℤ) : Prop :=
  ∃ T : ℝ, ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧
    ∀ t ≥ T, σ t ∈ (sheets p (π / 2) d.1 n).I ∧ a.u t = (sheets p (π / 2) d.1 n).pos (σ t)

end IGBlueprint.Lib.N46_1
