import IGBlueprint.Lib.N27_1_EligibilityGraph
import IGBlueprint.Lib.N27_1_Version
import IGBlueprint.Lib.N27_1_Flattenings

/-! Node 27.1, piece 13f: eligibility of the receiver is a Borel condition on its record, almost
surely. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}

-- 13f
theorem eligibleSet (hv : d.valid k) (hm : AEMeasurable d.rc d.P) :
    ∃ E : Set Rc, MeasurableSet E ∧ ∀ᵐ x ∂d.P, d.rc x ∈ E ↔ d.eligible k x := by
  have : IsProbabilityMeasure d.P := hv.1.2.2.1
  obtain ⟨F, hf⟩ := flattenings
  obtain ⟨E, hE, he⟩ := eligibilityGraph hv hf
  obtain ⟨S, hS, hae⟩ := version hE (d.P.map d.rc)
  refine ⟨S, hS, ?_⟩
  filter_upwards [ae_of_ae_map hm hae, he] with x h1 h2
  exact h1.trans h2

end Versions
end Items

end IGBlueprint.Lib.N27_1.Q025
