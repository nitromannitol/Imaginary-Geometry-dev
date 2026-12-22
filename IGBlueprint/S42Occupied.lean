import IGBlueprint.S42OccupiedData
import IGBlueprint.S40Gaps
import IGBlueprint.BoundaryTips

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 42.4. In packed logarithmic coordinates keep both limiting ends,
then take the physical image with the identifications restored. -/
theorem n42_4 (K : ℝ) (p : Seed) (D : PlaneDictionary)
    (hp : p.sector K) (hd : D.dense p rationalAngles) :
    ∀ᵐ x ∂wpField p.r,
      let h := sectorField p x
      let R := gapRanges K p h
      strictRanges D p h = R ∧ strictPhysical D p h = expPacked '' R ∧
      (8 ≤ K → R = packedSector p (sectorWalls p h)) := by
  sorry

end IGBlueprint
