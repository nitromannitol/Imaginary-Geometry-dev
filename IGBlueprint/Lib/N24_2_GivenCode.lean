import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_Run

/-! 24.2/17. A conditional law given a record can be read from a code of the record. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem given_code {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω}
    {H : Ω → X} {D : X → Z} {F : Z → X} {T : Ω → Y} {K : Z → Measure Y}
    (hm : Measurable H) (hd : Measurable D) (hf : Measurable F)
    (hr : ∀ᵐ ω ∂P, F (D (H ω)) = H ω)
    (hg : Given P (D ∘ H) T K) :
    Given P H T (K ∘ D) := by
  obtain ⟨-, hT, hK, hp, hrect⟩ := hg
  have hmap : P.map (D ∘ H) = (P.map H).map D := (Measure.map_map hd hm).symm
  rw [hmap] at hK hp
  refine ⟨hm.aemeasurable, hT, hK.comp_aemeasurable hd.aemeasurable,
    ae_of_ae_map hd.aemeasurable hp, fun A B hA hB => ?_⟩
  have h1 : {ω | H ω ∈ A ∧ T ω ∈ B} =ᵐ[P] {ω | (D ∘ H) ω ∈ F ⁻¹' A ∧ T ω ∈ B} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hr] with ω h
    simp only [mem_setOf_eq, mem_preimage, Function.comp_apply, h]
  have h2 : H ⁻¹' A =ᵐ[P] (D ∘ H) ⁻¹' (F ⁻¹' A) := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hr] with ω h
    simp only [mem_preimage, Function.comp_apply, h]
  rw [measure_congr h1, hrect _ B (hf hA) hB, Measure.restrict_congr_set h2]
  rfl

end IGBlueprint.Lib.N24_2
