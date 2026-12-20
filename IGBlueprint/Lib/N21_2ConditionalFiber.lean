import IGBlueprint.Lib.N21_2GivenMix
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.CondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- Standard Borel disintegration can be chosen jointly in the original
kernel parameter. Its sections agree with the conditional distributions
of each input law. -/
theorem exists_conditional_fiber {A B R Y : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated R]
    [StandardBorelSpace Y] [Nonempty Y]
    (κ : Kernel A B) [IsMarkovKernel κ] {D : A×B→R} {F : A×B→Y}
    (hD : Measurable D) (hF : Measurable F) :
    ∃ K : Kernel (A×R) Y,IsMarkovKernel K ∧
      (∀ a,Given (κ a) (fun y=>(a,D (a,y))) (fun y=>F (a,y)) K) ∧
      ∀ a,∀ᵐ y∂κ a,K (a,D (a,y))=condDistrib (fun y=>F (a,y)) (fun y=>D (a,y)) (κ a) (D (a,y)) := by
  let η := (Kernel.id ×ₖ κ).map (fun z=>(D z,F z))
  haveI : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ (hD.prodMk hF)
  let K := η.condKernel
  have hη (a : A) : η a=(κ a).map (fun y=>(D (a,y),F (a,y))) := by
    ext T hT
    rw [Kernel.map_apply _ (hD.prodMk hF),Measure.map_apply (hD.prodMk hF) hT,
      Kernel.id_prod_apply' _ _ ((hD.prodMk hF) hT),
      Measure.map_apply (show Measurable (fun y=> (D (a,y),F (a,y))) from (hD.prodMk hF).comp measurable_prodMk_left) hT]
    rfl
  have hfst (a : A) : Kernel.fst η a=(κ a).map (fun y=>D (a,y)) := by
    rw [Kernel.fst_apply, hη]
    change Measure.map Prod.fst (Measure.map (fun y=>(D (a,y),F (a,y))) (κ a))=_
    rw [Measure.map_map measurable_fst (show Measurable (fun y=>(D (a,y),F (a,y))) from (hD.prodMk hF).comp measurable_prodMk_left)]
    rfl
  refine ⟨K,inferInstance,?_ ,?_⟩
  · intro a
    let U (y : B) := D (a,y)
    let V (y : B) := F (a,y)
    let K' := K.comap (fun r=>(a,r)) measurable_prodMk_left
    haveI : IsMarkovKernel K' := Kernel.IsMarkovKernel.comap _ _
    have hU : Measurable U := hD.comp measurable_prodMk_left
    have hV : Measurable V := hF.comp measurable_prodMk_left
    have he : (κ a).map (fun y=>(U y,V y))=((κ a).map U) ⊗ₘ K' := by
      rw [← hη a,← hfst a]
      ext T hT
      conv_lhs => rw [← η.disintegrate K]
      rw [Kernel.compProd_apply hT,Measure.compProd_apply hT]
      apply lintegral_congr
      intro r
      rw [Kernel.comap_apply]
    have hGiven := given_of_compProd_ae hU.aemeasurable hV.aemeasurable K' he
    refine ⟨(measurable_const.prodMk hU).aemeasurable,hV.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
    intro S T hS hT
    let S' := (fun r : R=>(a,r)) ⁻¹' S
    exact hGiven.2.2.2.2 S' T (measurable_prodMk_left hS) hT
  · intro a
    have he := Kernel.condKernel_apply_eq_condKernel η a
    rw [hfst a] at he
    have h := ae_of_ae_map (hD.comp measurable_prodMk_left).aemeasurable he
    filter_upwards [h] with y hy
    change K (a,D (a,y))=(η a).condKernel (D (a,y)) at hy
    rw [hy,condDistrib]
    congr 2
    exact hη a

end IGBlueprint.Lib.N21_2
