import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.GivenOutput

/-! 27.1: a Given kernel computes weighted integrals of an event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem WeightGiven {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Z} {X : Ω → Y}
    {K : Kernel Z Y} [IsMarkovKernel K] (hk : Given P F X K)
    {B : Set Y} (hb : MeasurableSet B) {u : Z → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ ω, u (F ω) * B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) ∂P) =
      ∫⁻ ω, u (F ω) * K (F ω) B ∂P := by

  have h1 : AEMeasurable (fun ω => B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) P :=
    (measurable_const.indicator hb).comp_aemeasurable hk.2.1
  have h2 : AEMeasurable (fun ω => K (F ω) B) P :=
    (Kernel.measurable_coe K hb).comp_aemeasurable hk.1
  refine Measurable.ennreal_induction (motive := fun u =>
    (∫⁻ ω, u (F ω) * B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) ∂P) =
      ∫⁻ ω, u (F ω) * K (F ω) B ∂P) (fun c A hA => ?_) (fun f g _ hf hg ih1 ih2 => ?_)
    (fun f hf hm ih => ?_) hu
  · have e : ∀ v : Ω → ℝ≥0∞, (fun ω => A.indicator (fun _ => c) (F ω) * v ω) =
        (F ⁻¹' A).indicator (fun ω => c * v ω) := by
      intro v
      funext ω
      by_cases h : F ω ∈ A
      · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ F ⁻¹' A from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show ω ∉ F ⁻¹' A from h), zero_mul]
    have hn : NullMeasurableSet (F ⁻¹' A) P := hk.1.nullMeasurableSet_preimage hA
    rw [e (fun ω => B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)), e (fun ω => K (F ω) B),
      lintegral_indicator₀ hn, lintegral_indicator₀ hn, lintegral_const_mul'' c h1.restrict,
      lintegral_const_mul'' c h2.restrict,
      setLIntegral_given_kernel hk hA (g := B.indicator fun _ => (1 : ℝ≥0∞))
        (measurable_const.indicator hb)]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [lintegral_indicator_const hb, one_mul]
  · simp only [Pi.add_apply, add_mul]
    have m1 : AEMeasurable (fun ω => f (F ω) * B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) P :=
      (hf.comp_aemeasurable hk.1).mul h1
    have m2 : AEMeasurable (fun ω => f (F ω) * K (F ω) B) P := (hf.comp_aemeasurable hk.1).mul h2
    rw [lintegral_add_left' m1, lintegral_add_left' m2, ih1, ih2]
  · simp only [ENNReal.iSup_mul]
    have m1 : ∀ n, AEMeasurable (fun ω => f n (F ω) * B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) P :=
      fun n => ((hf n).comp_aemeasurable hk.1).mul h1
    have m2 : ∀ n, AEMeasurable (fun ω => f n (F ω) * K (F ω) B) P :=
      fun n => ((hf n).comp_aemeasurable hk.1).mul h2
    rw [lintegral_iSup' m1 (ae_of_all _ fun ω a b hab => mul_le_mul' (hm hab (F ω)) le_rfl),
      lintegral_iSup' m2 (ae_of_all _ fun ω a b hab => mul_le_mul' (hm hab (F ω)) le_rfl)]
    exact iSup_congr ih

end IGBlueprint.Lib.N27_1
