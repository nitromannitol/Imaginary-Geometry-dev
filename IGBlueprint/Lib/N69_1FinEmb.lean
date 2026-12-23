import IGBlueprint.Lib.N69_1FinDefs
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N7_4FinPCB

/-!
# Node 69.1: a pair of a parameter and a field as a function of one field

The library runs programs on a law of one field. `exists_sample`: a product law of a parameter and a field is the law of a function of one field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The constants embed the line. -/
theorem exists_line : ∃ j : ℝ → HField, MeasurableEmbedding j := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine ⟨fun c => shift 0 c, Measurable.measurableEmbedding ?_ fun a b h => ?_⟩
  · refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [N25_2Pin.shift_apply]
    exact measurable_const.add (measurable_id.mul_const _)
  · obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one (V := hWin) ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
    have h1 := congrArg (fun F : HField => F φ) h
    simp only [N25_2Pin.shift_apply, hφ] at h1
    simpa using h1

/-- What is used of the sample. -/
structure Sample {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (μ : Measure HField) (P : Measure HField) (s : HField → Y × HField)
    (κ : Y → Measure HField) : Prop where
  fin : IsFiniteMeasure P
  meas : Measurable s
  law : P.map s = ν.prod μ
  given : Given P (fun g => (s g).1) id κ
  fib : ∀ y, HasLawOn (κ y) (fun g => (s g).2) μ ∧ ∀ᵐ g ∂κ y, (s g).1 = y
  up : ∃ e : Y × HField → HField, MeasurePreserving e (ν.prod μ) P ∧ ∀ p, s (e p) = p

/-- **A product law is the law of a function of one field.** -/
theorem exists_sample {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (ν : Measure Y) [IsFiniteMeasure ν] (μ : Measure HField)
    [IsProbabilityMeasure μ] : ∃ (P : Measure HField) (s : HField → Y × HField) (κ : Y → Measure HField), Sample ν μ P s κ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨j, hj⟩ := exists_line
  have : Nonempty HField := ⟨j 0⟩
  set e : Y × HField → HField := fun p => j (embeddingReal (Y × HField) p) with he
  have hE : MeasurableEmbedding e := hj.comp (measurableEmbedding_embeddingReal _)
  obtain ⟨s, hs, hse⟩ : ∃ s : HField → Y × HField, Measurable s ∧ ∀ p, s (e p) = p :=
    ⟨Function.extend e id fun _ => Classical.arbitrary _, hE.measurable_extend measurable_id measurable_const,
      fun p => hE.injective.extend_apply _ _ p⟩
  have hsm : ∀ y : Y, Measurable fun h : HField => e (y, h) := fun y => hE.measurable.comp measurable_prodMk_left
  have hkm : Measurable fun y : Y => μ.map fun h => e (y, h) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : ∀ y, (μ.map fun h => e (y, h)) B = μ (Prod.mk y ⁻¹' (e ⁻¹' B)) := fun y => Measure.map_apply (hsm y) hB
    simp only [h1]
    exact measurable_measure_prodMk_left (hE.measurable hB)
  have hsc : s ∘ e = id := funext hse
  refine ⟨(ν.prod μ).map e, s, fun y => μ.map fun h => e (y, h), ⟨inferInstance, hs, ?_, ⟨(measurable_fst.comp hs).aemeasurable, aemeasurable_id,
    hkm.aemeasurable, Eventually.of_forall fun y => ⟨by rw [Measure.map_apply (hsm y) MeasurableSet.univ, preimage_univ, measure_univ]⟩, fun A B hA hB => ?_⟩, fun y => ⟨⟨?_, ?_⟩, ?_⟩, e, ⟨hE.measurable, rfl⟩, hse⟩⟩
  · rw [Measure.map_map hs hE.measurable, hsc, Measure.map_id]
  · have hA' : MeasurableSet {g | (s g).1 ∈ A} := (measurable_fst.comp hs) hA
    have hf : Measurable fun g => (μ.map fun h => e ((s g).1, h)) B := (Measure.measurable_coe hB).comp (hkm.comp (measurable_fst.comp hs))
    rw [show ((fun g => (s g).1) ⁻¹' A) = {g | (s g).1 ∈ A} from rfl, setLIntegral_map hA' hf hE.measurable]
    show (Measure.map e (ν.prod μ)) ({g | (s g).1 ∈ A} ∩ B) = _
    rw [Measure.map_apply hE.measurable (hA'.inter hB)]
    have h1 : e ⁻¹' {g | (s g).1 ∈ A} = A ×ˢ univ := by ext p; simp [hse]
    have h2 : e ⁻¹' ({g | (s g).1 ∈ A} ∩ B) = (Prod.fst ⁻¹' A) ∩ e ⁻¹' B := by ext p; simp [hse]
    rw [h1, h2, Measure.prod_apply ((measurable_fst hA).inter (hE.measurable hB))]
    simp only [hse]
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod (fun x : Y × HField => (Measure.map (fun h => e (x.1, h)) μ) B)
      (show Measurable fun x : Y × HField => (Measure.map (fun h => e (x.1, h)) μ) B from
        (Measure.measurable_coe hB).comp (hkm.comp measurable_fst)).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, Measure.map_apply (hsm y) hB]
      congr 1; ext h; simp [hy]
    · rw [indicator_of_notMem hy]
      convert measure_empty (μ := μ); ext h; simp [hy]
  · exact (measurable_snd.comp hs).aemeasurable
  · show (Measure.map (fun h => e (y, h)) μ).map (fun g => (s g).2) = μ
    rw [Measure.map_map (show Measurable fun g => (s g).2 from measurable_snd.comp hs) (hsm y)]
    have : ((fun g => (s g).2) ∘ fun h => e (y, h)) = id := funext fun h => by simp [hse]
    rw [this, Measure.map_id]
  · refine (ae_map_iff (hsm y).aemeasurable ((measurable_fst.comp hs) (measurableSet_singleton y))).2 (Eventually.of_forall fun h => ?_)
    show (s (e (y, h))).1 = y
    rw [hse]

end IGBlueprint.Lib.N69_1Fin
