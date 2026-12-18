import IGBlueprint.Laws

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- A measurable change of the observed variable pushes forward its conditional law. -/
theorem given_comp_output {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {Q : X → Measure Y} (h : Given P F G Q) {T : Y → Z} (hT : Measurable T) :
    Given P F (T ∘ G) (fun x => (Q x).map T) := by
  obtain ⟨hF, hG, hQ, hprob, hrect⟩ := h
  refine ⟨hF, hT.comp_aemeasurable hG, (Measure.measurable_map T hT).comp_aemeasurable hQ, ?_, ?_⟩
  · filter_upwards [hprob] with x hx
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hx
  · intro A B hA hB
    have he := hrect A (T ⁻¹' B) hA (hB.preimage hT)
    change P {ω | F ω ∈ A ∧ G ω ∈ T ⁻¹' B} = _
    rw [he]
    exact lintegral_congr fun ω => (Measure.map_apply hT hB).symm

end IGBlueprint.Lib.N29_2
