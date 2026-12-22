import IGBlueprint.S63HostData
import IGBlueprint.Exceptional

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 63.1. Work simultaneously on the original prescribed list.
In particular old-side visits are tested in the resolved chart. -/
theorem n63_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    (∃ i j, 0 < P {x | (Host.mk K (B x) i j).clean}) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → d.resolved ∧ ∀ s, d.twoShores s := by
  sorry

end IGBlueprint
