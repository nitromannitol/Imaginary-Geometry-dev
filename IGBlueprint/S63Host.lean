import IGBlueprint.S63HostData
import IGBlueprint.Exceptional
import IGBlueprint.Lib.N63_1Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets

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
  exact (Lib.N63_1Fin.n63_1_of n34_2 n34_3 n34_4 n35_3) P K B hK hB

end IGBlueprint
