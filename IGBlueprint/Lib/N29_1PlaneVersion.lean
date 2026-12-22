import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.S28Graph

/-!
# Node 29.1: every good seed below 4 has a plane version

This uses 28.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

theorem exists_planeVersion_of_good {p : Seed} (hp : p.good) (hk : p.q < 4) :
    ∃ F, PlaneVersion p F := by
  obtain ⟨α, hα, hpe⟩ := seed_eq_flow hp
  have h := (n28_3 p.q α p.b ⟨hp.1, hk⟩ hα).2.2.2.1
  rw [← hpe] at h
  exact h

end IGBlueprint.Lib.N29_1
