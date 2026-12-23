import IGBlueprint.S32WallsData
import IGBlueprint.LensFields
import IGBlueprint.Lib.N32_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 32.3. Full directed paths on both walls, including through
repeated visits. Each half uses only its components after the
two marked walls are given. -/
theorem n32_3 {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray) (hk : flowing k)
    (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let H₀ := reduceField (period k) ∘ h
    let c := planeContour k ∘ H₀
    let Z := fun x => ((L x).ground,(L x).companion (R x))
    let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
    (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
    Recovers P (fun x => (c x).side z .left)
      (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
    Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z := by
  exact Lib.N32_3Fin.n32_3 k P z h L R hk hp hl hr

end IGBlueprint
