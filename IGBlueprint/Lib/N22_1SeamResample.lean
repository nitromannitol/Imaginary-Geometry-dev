import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureComp

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Sample the new entire field conditional on the retained collar and
interior observation. The target field marginal is exactly the desired
new marginal, and the joint retained path/observation law is preserved. -/
theorem resample_retained {R X Y Z : Type} [MeasurableSpace R] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableEq Y] [StandardBorelSpace Z] [Nonempty Z]
    {Q : Measure (R×X)} [IsProbabilityMeasure Q] {P : Measure Z} [IsProbabilityMeasure P]
    {H : X→Y} {G : Z→Y} (hH : Measurable H) (hG : Measurable G)
    (hLaw : Q.map (H ∘ Prod.snd)=P.map G) :
    ∃ J : Measure (R×Z),IsProbabilityMeasure J ∧ J.map Prod.snd=P ∧
      J.map (fun z=>(z.1,G z.2))=Q.map (fun z=>(z.1,H z.2)) := by
  let κ := condDistrib id G P
  let η : Kernel (R×X) Z := κ.comap (H ∘ Prod.snd) (hH.comp measurable_snd)
  let C := Q ⊗ₘ η
  let I (z : (R×X)×Z) := (z.1.1,z.2)
  have hI : Measurable I := measurable_fst.fst.prodMk measurable_snd
  have hC : IsProbabilityMeasure C := inferInstance
  let J := C.map I
  have hκ : P.map G ⊗ₘ κ=P.map (fun z=>(G z,z)) := compProd_map_condDistrib hG.aemeasurable measurable_id.aemeasurable
  have hS : ∀ᵐ z∂P.map G,∀ᵐ w∂κ z,G w=z := by
    let S : Set (Y×Z) := {z|G z.2=z.1}
    have hSm : MeasurableSet S := measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
    apply (Measure.ae_compProd_iff hSm).1
    rw [hκ]
    exact (ae_map_iff (hG.prodMk measurable_id).aemeasurable hSm).2 (ae_of_all _ fun _=>rfl)
  have hM : ∀ᵐ z∂C,G z.2=H z.1.2 := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hG.comp measurable_snd) (hH.comp measurable_fst.snd))
    have hAE := ae_of_ae_map (hH.comp measurable_snd).aemeasurable (hLaw.symm ▸ hS)
    filter_upwards [hAE] with z hz
    exact hz
  refine ⟨J,(Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance,?_,?_⟩
  · change (C.map I).map Prod.snd=P
    rw [Measure.map_map measurable_snd hI]
    change C.map Prod.snd=P
    ext B hB
    rw [Measure.map_apply measurable_snd hB,Measure.compProd_apply (measurable_snd hB)]
    have he (z : R×X) : η z (Prod.mk z ⁻¹' (Prod.snd ⁻¹' B))=κ (H z.2) B := by rw [Kernel.comap_apply];rfl
    simp_rw [he]
    change (∫⁻ z,κ ((H∘Prod.snd) z) B∂Q)=P B
    rw [←lintegral_map (κ.measurable_coe hB) (hH.comp (measurable_snd : Measurable (Prod.snd : R×X→X))),hLaw]
    have hh := congrArg (fun ν : Measure (Y×Z)=>ν (Prod.snd ⁻¹' B)) hκ
    have hm : Measurable (fun z : Z=>(G z,z)) := hG.prodMk measurable_id
    rw [Measure.compProd_apply (measurable_snd hB),Measure.map_apply hm (measurable_snd hB)] at hh
    exact hh
  · change (C.map I).map _=_
    have hG' : Measurable (fun z : R×Z=>(z.1,G z.2)) := measurable_fst.prodMk (hG.comp measurable_snd)
    rw [Measure.map_map hG' hI]
    have he : (fun z : (R×X)×Z=>(z.1.1,G z.2))=ᵐ[C] fun z=>(z.1.1,H z.1.2) := hM.mono fun z hz=>Prod.ext rfl hz
    change C.map (fun z=>(z.1.1,G z.2))=_
    rw [Measure.map_congr he]
    change C.map ((fun z : R×X=>(z.1,H z.2)) ∘ Prod.fst)=_
    have hH' : Measurable (fun z : R×X=>(z.1,H z.2)) := measurable_fst.prodMk (hH.comp measurable_snd)
    rw [←Measure.map_map hH' measurable_fst]
    rw [show C.map Prod.fst=Q from Measure.fst_compProd Q η]

end IGBlueprint.Lib.N22_1
