import IGBlueprint.S34CellsData
import IGBlueprint.ContourCells
import IGBlueprint.Lib.N34_3_Close
import IGBlueprint.Lib.N34_4PocketChoice
import IGBlueprint.Lib.N34_4Close

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {Ω : Type} [MeasurableSpace Ω]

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
  exact Lib.N34_3.n34_3_of_choice k P z h L R @n28_3 @n29_5 @n29_7 @n29_8
    (fun k θ P z h L R a b => (n31_6 k θ P z h L R a b).mono fun _ hx => hx.1) @n32_2 @n32_3
    hk hu hp hl hr (fun s μ _ hμ => Lib.N34_4.pocket_choice s μ hμ)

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
  exact Lib.N34_4.n34_4_closed k P z h L R hk hu hp hl hr

end IGBlueprint
