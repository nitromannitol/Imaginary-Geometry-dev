import IGBlueprint.ContourCells

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {Ω : Type} [MeasurableSpace Ω]

def wallData (L R : Ω → Ray) (x : Ω) := ((L x).ground,(L x).companion (R x))
def wallSection (k : ℝ) (L : Ω → Ray) (h : Ω → PlaneField) (x : Ω) :=
  (L x).groundField (.flow k 0 0) (h x)
def ordinaryContour (k : ℝ) (h : PlaneField) := planeContour k (reduceField (period k) h)

/-- 34.3. K = dual k. This includes k = 2. -/
theorem n34_3 (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ (c x).singleDisk k (d x) z) ∧
    cellLaw P k z d (wallSection k L h) c := by
  sorry

/-- 34.4. The order of a past block is reversed by Contour.outward. -/
theorem n34_4 (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ ∀ e, (c x).onDisks k (d x) z e) ∧
    cellLaw P k z d (wallSection k L h) c := by
  sorry

end IGBlueprint
