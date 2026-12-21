import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.MeasureTheory.Measure.Count

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Independent sigma-finite intensity does not change the conditional law
of the field when the independent coordinate is also observed. -/
theorem given_independent_prod {Ω X Y Z : Type} [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} [SigmaFinite Q] {H : Ω→X} {F : Ω→Y}
    (hH : Measurable H) (hF : Measurable F) (K : Kernel X Y) [IsMarkovKernel K]
    (h : Given Q H F K) : Given (Q.prod ν)
      (fun z : Ω×Z=>(H z.1,z.2)) (fun z : Ω×Z=>F z.1) (fun z=>K z.1) := by
  have hHm : Measurable (fun z : Ω×Z=>(H z.1,z.2)) := (hH.comp measurable_fst).prodMk measurable_snd
  have hFm : Measurable (fun z : Ω×Z=>F z.1) := hF.comp measurable_fst
  refine ⟨hHm.aemeasurable,hFm.aemeasurable,(K.measurable.comp measurable_fst).aemeasurable,
    ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  let S : Set (Ω×Z) := {z | (H z.1,z.2)∈A ∧ F z.1∈B}
  have hS : MeasurableSet S := (hHm hA).inter (hFm hB)
  let T := (fun z : Ω×Z=>(H z.1,z.2)) ⁻¹' A
  have hT : MeasurableSet T := hHm hA
  change (Q.prod ν) S=∫⁻ z in T,K (H z.1) B∂Q.prod ν
  have hI : Measurable (T.indicator (fun z : Ω×Z=>K (H z.1) B)) := ((K.measurable_coe hB).comp (hH.comp measurable_fst)).indicator hT
  rw [Measure.prod_apply_symm hS,←lintegral_indicator hT,lintegral_prod_symm' _ hI]
  apply lintegral_congr
  intro n
  let A' := (fun x : X=>(x,n)) ⁻¹' A
  have hA' : MeasurableSet A' := measurable_prodMk_right hA
  have he : (fun x : Ω=>(x,n)) ⁻¹' S={x|H x∈A' ∧ F x∈B} := rfl
  rw [he,h.2.2.2.2 A' B hA' hB,←lintegral_indicator (hH hA')]
  apply lintegral_congr
  intro x
  rfl

end IGBlueprint.Lib.N22_1
