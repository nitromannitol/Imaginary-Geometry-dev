import IGBlueprint.Lib.N27_1_WeightGiven
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.GivenOutput

/-! 27.1: conditional independence promotes the local kernel to the full field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem PromoteLocal {Ω Z Y D : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace D] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → Z} {X : Ω → Y} {L : Z → D} (hl : Measurable L)
    {Q : Kernel D Z} [IsMarkovKernel Q] (hq : Given P (L ∘ F) F Q)
    {M : Kernel D Y} [IsMarkovKernel M] (hm : Given P (L ∘ F) X M)
    (hc : CondIndepGivenKernel P X F L Q) :
    Given P F X (fun z => M (L z)) := by

  refine ⟨hq.2.1, hm.2.1, (M.measurable.comp hl).aemeasurable,
    ae_of_all _ fun z => by
      show IsProbabilityMeasure (M (L z))
      infer_instance, fun A B hA hB => ?_⟩
  have hnA : NullMeasurableSet (F ⁻¹' A) P := hq.2.1.nullMeasurableSet_preimage hA
  have hnB : NullMeasurableSet (X ⁻¹' B) P := hm.2.1.nullMeasurableSet_preimage hB
  have e1 : ∀ ω, (F ⁻¹' A ∩ X ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω =
      B.indicator (fun _ => 1) (X ω) * A.indicator (fun _ => 1) (F ω) := by
    intro ω
    by_cases h1 : F ω ∈ A <;> by_cases h2 : X ω ∈ B <;> simp [indicator, h1, h2]
  have h0 : P {ω | F ω ∈ A ∧ X ω ∈ B} =
      ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * A.indicator (fun _ => 1) (F ω) ∂P := by
    rw [← lintegral_congr e1, lintegral_indicator_const₀ (hnA.inter hnB), one_mul]
    rfl
  rw [h0, hc (B.indicator fun _ => 1) (A.indicator fun _ => 1) (measurable_const.indicator hB)
    (measurable_const.indicator hA)]
  have e2 : ∀ d, (∫⁻ T, A.indicator (fun _ => (1 : ℝ≥0∞)) T ∂Q d) = Q d A := fun d => by
    rw [lintegral_indicator_const hA, one_mul]
  simp only [e2]
  have h3 := WeightGiven hm hB (Kernel.measurable_coe Q hA)
  have h4 := WeightGiven hq hA (Kernel.measurable_coe M hB)
  have h5 : (∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * Q (L (F ω)) A ∂P) =
      ∫⁻ ω, M (L (F ω)) B * A.indicator (fun _ => (1 : ℝ≥0∞)) (F ω) ∂P := by
    calc _ = ∫⁻ ω, Q (L (F ω)) A * B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) ∂P :=
          lintegral_congr fun ω => mul_comm _ _
      _ = ∫⁻ ω, Q (L (F ω)) A * M (L (F ω)) B ∂P := h3
      _ = ∫⁻ ω, M (L (F ω)) B * Q (L (F ω)) A ∂P := lintegral_congr fun ω => mul_comm _ _
      _ = _ := h4.symm
  rw [h5, ← lintegral_indicator₀ hnA]
  refine lintegral_congr fun ω => ?_
  by_cases h1 : F ω ∈ A <;> simp [indicator, h1]

end IGBlueprint.Lib.N27_1
