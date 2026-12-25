import IGBlueprint.S76Quantum
import MoTWeld.Nodes76

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The strip coordinates with the median translation exist; and whenever the boundary limits exist
in such coordinates, the two measures along the time line agree and do not charge multiple visits.
That the boundary limits exist is not claimed. -/
theorem n76_2 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure PlaneField) (hP : planeUnitPinned γ W P) :
    ∀ᵐ x ∂(thinInwardLaw γ W).prod P,
      (∃ D, resolvesBeads γ x.1 x.2 D) ∧
      ∀ D : ℕ → QuantumBead, resolvesBeads γ x.1 x.2 D → DiffuseLimits γ D →
        alongShore γ D .left = alongShore γ D .right ∧
          ∀ s, alongShore γ D s (repeatedTimes x.1) = 0 := by
  exact MoT.Weld.n76_2 γ W hγ hW P hP

end IGBlueprint
