import IGBlueprint.S63GapData
import IGBlueprint.Lib.N63_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 63.2. The incoming arc can be a witness from the real line,
or a short ordinary representative with an earlier marked cut. -/
theorem n63_2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    recordRead (dual K) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → ∀ s e l, d.receives s e l := by
  exact Lib.N63_2Fin.n63_2 P K B hK hB

end IGBlueprint
