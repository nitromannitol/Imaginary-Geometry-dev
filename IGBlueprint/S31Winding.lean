import IGBlueprint.S31WindingData
import IGBlueprint.Lib.N31_6Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {ι Ω : Type} [MeasurableSpace Ω]

/-- 31.6. The winding is signed, using the order of the two joins. -/
theorem n31_6 [Countable ι] (k θ : ℝ) (P : Measure Ω) (z : ι → ℂ)
    (h : Ω → PlaneField) (L R : Ω → ι → Ray)
    (hl : planeSamples k θ P z h L) (hr : planeSamples k (θ+π) P z h R) :
    ∀ᵐ x ∂P,
      (∀ i j, z i ≠ z j → ∃! e, attachesTo k θ z (L x) i j e) ∧
      ∀ i j a, z i ≠ z j → z i ≠ z a → z j ≠ z a →
        let e := fun u => port k θ z (L x) u a
        (walkAround z (L x) (R x) i j).winds (z a) (((e i).val : ℤ) - (e j).val) := by
  exact Lib.N31_6Fin.n31_6 k θ P z h L R hl hr

end IGBlueprint
