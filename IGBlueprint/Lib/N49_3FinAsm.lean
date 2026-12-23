import IGBlueprint.Lib.N49_3FinSpl

/-!
# Node 49.3: assembly of the steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 49.3 from its steps.** -/
theorem statement_of (hC : CutStep) (hL : LoseStep) (hH : HalfStep) (hS : StartStep) (hR : RunStep) : Statement := by
  intro K w hK hw
  refine ⟨fun v hv => ?_, fun u hu v hv => ?_⟩
  · filter_upwards [hS K w hK hw v hv] with g hg
    exact splitLaw_of hC hL hg.1 hg.2
  · filter_upwards [hR K w hK hw u hu, hR K w hK hw v hv] with g h1 h2
    obtain ⟨a1, a2, a3⟩ := hH ⟨K, w, u, g⟩ hu h1
    obtain ⟨b1, b2, b3⟩ := hH ⟨K, w, v, g⟩ hv h2
    refine ⟨a1, b1, fun he => ?_⟩
    obtain ⟨-, -, c1, c2, c3⟩ := a1
    obtain ⟨-, -, d1, d2, d3⟩ := b1
    unfold cell at c1 c2 d1 d2 ⊢
    rw [← he] at d1 d2 d3 ⊢
    exact cells_eq hL a2 a3 c1 d1 c2 d2 c3 d3

end IGBlueprint.Lib.N49_3Fin
