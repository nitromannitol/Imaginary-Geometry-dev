import IGBlueprint.Lib.N5_3FullLawReduction
import Mathlib.Probability.Kernel.Disintegration.Unique

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Equivalent observations (up to null sets) give the same conditional
distribution, read through the measurable reconstruction of the first. -/
theorem given_equivalent_input {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω}
    {F : Ω → X} {G : Ω → Y} {T : Ω → Z} {K : X → Measure Z}
    (h : Given P F T K) {read : Y → X} {join : X → Y}
    (hr : Measurable read) (hj : Measurable join)
    (he : F =ᵐ[P] read ∘ G) (he' : G =ᵐ[P] join ∘ F) :
    Given P G T (K ∘ read) := by
  have hG : AEMeasurable G P := (hj.comp_aemeasurable h.1).congr he'.symm
  have hm : (P.map G).map read = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hG,Measure.map_congr he.symm]
  refine ⟨hG,h.2.1,?_,?_,?_⟩
  · have hmK : AEMeasurable K ((P.map G).map read) := hm.symm ▸ h.2.2.1
    exact hmK.comp_measurable hr
  · exact ae_of_ae_map hr.aemeasurable (hm.symm ▸ h.2.2.2.1)
  · intro A B hA hB
    have hset : {ω | G ω ∈ A ∧ T ω ∈ B} =ᵐ[P] {ω | F ω ∈ join ⁻¹' A ∧ T ω ∈ B} := by
      filter_upwards [he'] with ω hω
      simp [hω,Function.comp_def]
    have hpre : G ⁻¹' A =ᵐ[P] F ⁻¹' (join ⁻¹' A) := by
      filter_upwards [he'] with ω hω
      simp [hω,Function.comp_def]
    rw [measure_congr hset,h.2.2.2.2 _ _ (hj hA) hB,Measure.restrict_congr_set hpre]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [he] with ω hω
    exact congrArg (fun x => K x B) hω

/-- Two measurable probability kernels satisfying the same conditional law
are equal almost everywhere for the observation law. -/
theorem given_kernel_unique {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K L : X → Measure Y} (hK : Given P F G K) (hL : Given P F G L) :
    K =ᵐ[P.map F] L := by
  obtain ⟨κ,hκ,hκK,hκlaw⟩ := N1_1.map_pair_eq_compProd hK
  obtain ⟨η,hη,hηL,hηlaw⟩ := N1_1.map_pair_eq_compProd hL
  letI := hκ
  letI := hη
  have he : P.map (fun z => (F z,G z)) = (P.map (fun z => (F z,G z))).fst ⊗ₘ κ := by
    rw [Measure.fst,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hK.1.prodMk hK.2.1)]
    exact hκlaw
  have he' : P.map (fun z => (F z,G z)) = (P.map (fun z => (F z,G z))).fst ⊗ₘ η := by
    rw [Measure.fst,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hK.1.prodMk hK.2.1)]
    exact hηlaw
  have hk := eq_condKernel_of_measure_eq_compProd κ he
  have hl := eq_condKernel_of_measure_eq_compProd η he'
  rw [Measure.fst,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hK.1.prodMk hK.2.1)] at hk hl
  change κ =ᵐ[P.map F] (P.map (fun z => (F z,G z))).condKernel at hk
  change η =ᵐ[P.map F] (P.map (fun z => (F z,G z))).condKernel at hl
  filter_upwards [hκK,hηL,hk,hl] with x h1 h2 h3 h4
  exact h1.symm.trans (h3.trans (h4.symm.trans h2))

end IGBlueprint.Lib.N5_3
