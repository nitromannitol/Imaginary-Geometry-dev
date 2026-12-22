import IGBlueprint.Lib.N28_4PolarRadial
import IGBlueprint.Lib.N28_4PolarPlane
import IGBlueprint.Lib.N28_4PolarRotate
import IGBlueprint.Lib.N28_4PolarReduce
import IGBlueprint.Lib.N24_5H

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

/-! Points away from the seed are polar for the ray with force points. -/

namespace IGBlueprint.Lib.N28_4

open IGBlueprint IGBlueprint.Lib

/-- A fixed point different from the origin is almost surely not on the ray. -/
theorem polarity (p : Seed) (hp : p.good) (hk : p.q < 4) {y : ℂ} (hy : y ≠ 0) :
    ∀ᵐ e ∂p.rayLaw, y ∉ range e.η :=
  polarity_of_rotation_area p hp (PolarPieces.rotation p hp)
    (PolarPieces.plane_area hp.1 hp.2 (IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp)
      fun _ _ hx => PolarPieces.radial_area hp.1 hk hp.2 hx) hy

end IGBlueprint.Lib.N28_4
