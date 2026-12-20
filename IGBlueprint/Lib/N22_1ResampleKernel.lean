import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Resampling by a Markov kernel depending only on the retained field
observation composes its conditional kernel, also for a sigma-finite
absolute entrance intensity. -/
theorem resample_kernel_pair {Ω H X Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [SFinite P]
    {R : Ω→H} {F : Ω→X} (hR : Measurable R) (hF : Measurable F)
    {K : Kernel H X} [IsMarkovKernel K] (L : Kernel X Y) [IsMarkovKernel L]
    (h : P.map (fun x=>(R x,F x))=P.map R ⊗ₘ K) :
    (P ⊗ₘ L.comap F hF).map (fun x=>(R x.1,x.2))=P.map R ⊗ₘ (L ∘ₖ K) := by
  let C := P ⊗ₘ L.comap F hF
  let G (x : Ω×Y) := (R x.1,x.2)
  have hG : Measurable G := (hR.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf=>?_
  change (∫⁻ z,f z∂C.map G)=(∫⁻ z,f z∂P.map R ⊗ₘ (L ∘ₖ K))
  rw [lintegral_map hf hG,show C=P ⊗ₘ L.comap F hF from rfl]
  change (∫⁻ z,(f∘G) z∂P ⊗ₘ L.comap F hF)=_
  rw [Measure.lintegral_compProd (hf.comp hG),Measure.lintegral_compProd hf]
  let g (x : H×X) := ∫⁻ y,f (x.1,y)∂L x.2
  have hg : Measurable g := by
    exact Measurable.lintegral_kernel_prod_right' (κ:=L.comap Prod.snd measurable_snd)
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  change (∫⁻ x,g (R x,F x)∂P)=_
  rw [←lintegral_map hg (hR.prodMk hF),h,Measure.lintegral_compProd hg]
  refine lintegral_congr fun z=>?_
  change (∫⁻ x,∫⁻ y,f (z,y)∂L x∂K z)=∫⁻ y,f (z,y)∂(L ∘ₖ K) z
  rw [Kernel.comp_apply]
  change (∫⁻ x,∫⁻ y,(f∘Prod.mk z) y∂L x∂K z)=∫⁻ y,(f∘Prod.mk z) y∂(L ∘ₘ K z)
  rw [Measure.lintegral_bind L.measurable.aemeasurable (hf.comp measurable_prodMk_left).aemeasurable]

end IGBlueprint.Lib.N22_1
