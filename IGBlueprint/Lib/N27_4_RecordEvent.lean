import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N22_1FiberUniqueRead

/-! A quantity determined by the window is recorded by it (Node 27.4, card 121). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem recorded_by_window {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure HField} [IsProbabilityMeasure P] {A : HField → Window}
    {F : HField → Y} (ha : Measurable A) (hf : Measurable F)
    {E : Set HField} (he : ∀ᵐ h ∂P, h ∈ E)
    (hu : ∀ x ∈ E, ∀ y ∈ E, A x = A y → F x = F y)
    (R : HField → Z) (p : Z → Window) (hp : Measurable p) (hr : ∀ h, A h = p (R h)) :
    Recorded P (readSigma P R) F := by
  refine ⟨hf.aemeasurable, fun V hV => ?_⟩
  have hC : MeasurableSet (F ⁻¹' V) := hf hV
  have hX : Measurable ((F ⁻¹' V).indicator fun _ => (1 : ℝ)) := measurable_const.indicator hC
  have hw : Measurable fun h => windowCode (A h) := measurable_windowCode.comp ha
  haveI : IsProbabilityMeasure (P.map fun h => windowCode (A h)) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  haveI : Nonempty HField := ⟨0⟩
  obtain ⟨-, g, hg, hgX⟩ := N22_1.recovers_of_conull_fiber_unique (P := P) hw hX he
    fun x hx y hy h => by
      have h1 : F x = F y := hu x hx y hy (windowCode_injective h)
      have h2 : x ∈ F ⁻¹' V ↔ y ∈ F ⁻¹' V := by
        rw [mem_preimage, mem_preimage, h1]
      by_cases h3 : x ∈ F ⁻¹' V
      · rw [indicator_of_mem h3, indicator_of_mem (h2.1 h3)]
      · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 => h3 (h2.2 h4)]
  have hk : Known P (observed R) (F ⁻¹' V) := by
    refine ⟨R ⁻¹' {z | g (windowCode (p z)) = 1},
      ⟨_, (hg.comp (measurable_windowCode.comp hp)) (measurableSet_singleton (1 : ℝ)), rfl⟩, ?_⟩
    filter_upwards [hgX] with h h1
    have h2 : h ∈ R ⁻¹' {z | g (windowCode (p z)) = 1} ↔ g (windowCode (A h)) = 1 := by
      rw [hr h]
      rfl
    rw [h2, h1]
    by_cases h3 : h ∈ F ⁻¹' V
    · rw [indicator_of_mem h3]
      exact ⟨fun _ => rfl, fun _ => h3⟩
    · rw [indicator_of_notMem h3]
      exact ⟨fun h4 => absurd h4 h3, fun h4 => absurd h4 zero_ne_one⟩
  exact ⟨F ⁻¹' V, MeasurableSpace.measurableSet_generateFrom ⟨hC, hk⟩, ae_of_all _ fun _ => Iff.rfl⟩

end IGBlueprint.Lib.N27_4
