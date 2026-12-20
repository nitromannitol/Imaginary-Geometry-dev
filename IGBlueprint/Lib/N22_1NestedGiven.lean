import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A conditional field kernel whose exterior disintegration is the
same at almost every history yields the exterior disintegration of the
joint history and retained-field observation. -/
theorem nested_given_exterior_source {Ω R X Y Z : Type}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} {A : Ω→R} {F : Ω→X}
    (hA : Measurable A) (hF : Measurable F) [SigmaFinite (P.map A)]
    (K : Kernel R X) [IsMarkovKernel K] (hK : Given P A F K)
    {B : X→Y} {C : X→Z} (hB : Measurable B) (hC : Measurable C)
    (L : Kernel Y Z) [IsMarkovKernel L]
    (hL : ∀ᵐ x∂P,Given (K (A x)) B C L) :
    P.map (fun x=>((A x,B (F x)),C (F x)))=
      P.map (fun x=>(A x,B (F x))) ⊗ₘ L.comap Prod.snd measurable_snd := by
  let μ := P.map A
  let J := P.map (fun x=>(A x,F x))
  have hJ : J=μ ⊗ₘ K := given_sigmaFinite_pair hA hF hK
  let S (p : R×X) := (p.1,B p.2)
  let T (p : R×X) := (S p,C p.2)
  have hS : Measurable S := measurable_fst.prodMk (hB.comp measurable_snd)
  have hT : Measurable T := hS.prodMk (hC.comp measurable_snd)
  change P.map (T∘fun x=>(A x,F x))=
    P.map (S∘fun x=>(A x,F x)) ⊗ₘ L.comap Prod.snd measurable_snd
  rw [←Measure.map_map hT (hA.prodMk hF),←Measure.map_map hS (hA.prodMk hF)]
  change J.map T=(J.map S) ⊗ₘ L.comap Prod.snd measurable_snd
  rw [hJ]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hT]
  change (∫⁻ x,(f∘T) x∂μ ⊗ₘ K)=_
  rw [Measure.lintegral_compProd (hf.comp hT),Measure.lintegral_compProd hf]
  let g (z : R×Y) := ∫⁻ w,f (z,w)∂L z.2
  have hg : Measurable g := Measurable.lintegral_kernel_prod_right'
    (κ:=L.comap Prod.snd measurable_snd) hf
  change (∫⁻ r,∫⁻ x,f ((r,B x),C x)∂K r∂μ)=∫⁻ z,g z∂(μ ⊗ₘ K).map S
  rw [lintegral_map hg hS]
  change _=(∫⁻ x,(g∘S) x∂μ ⊗ₘ K)
  rw [Measure.lintegral_compProd (hg.comp hS)]
  have h₁ : Measurable (fun r=>∫⁻ x,f ((r,B x),C x)∂K r) := Measurable.lintegral_kernel_prod_right' (hf.comp hT)
  have h₂ : Measurable (fun r=>∫⁻ x,g (S (r,x))∂K r) := Measurable.lintegral_kernel_prod_right' (hg.comp hS)
  change (∫⁻ r,∫⁻ x,f ((r,B x),C x)∂K r∂P.map A)=(∫⁻ r,∫⁻ x,g (S (r,x))∂K r∂P.map A)
  rw [lintegral_map h₁ hA,lintegral_map h₂ hA]
  apply lintegral_congr_ae
  filter_upwards [hL] with ω hr
  let r := A ω
  change (∫⁻ x,f ((r,B x),C x)∂K r) = ∫⁻ x,g (S (r,x))∂K r
  haveI : IsProbabilityMeasure ((K r).map B) := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hpair := given_sigmaFinite_pair hB hC hr
  have hm : Measurable (fun p : Y×Z=>f ((r,p.1),p.2)) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  calc
    (∫⁻ x,f ((r,B x),C x)∂K r)=∫⁻ p,f ((r,p.1),p.2)∂(K r).map (fun x=>(B x,C x)) := by
      rw [lintegral_map hm (hB.prodMk hC)]
    _=∫⁻ y,∫⁻ z,f ((r,y),z)∂L y∂(K r).map B := by
      rw [hpair,Measure.lintegral_compProd hm]
    _=∫⁻ x,g (S (r,x))∂K r := by
      change (∫⁻ y,g (r,y)∂(K r).map B)=_
      rw [lintegral_map (show Measurable (fun y : Y=>g (r,y)) from hg.comp measurable_prodMk_left) hB]
      try rfl

/-- A conditional field kernel whose exterior disintegration is the
same at almost every history yields the exterior disintegration of the
joint history and retained-field observation. -/
theorem nested_given_exterior {Ω R X Y Z : Type}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} {A : Ω→R} {F : Ω→X}
    (hA : Measurable A) (hF : Measurable F) [SigmaFinite (P.map A)]
    (K : Kernel R X) [IsMarkovKernel K] (hK : Given P A F K)
    {B : X→Y} {C : X→Z} (hB : Measurable B) (hC : Measurable C)
    (L : Kernel Y Z) [IsMarkovKernel L]
    (hL : ∀ᵐ r∂P.map A,Given (K r) B C L) :
    P.map (fun x=>((A x,B (F x)),C (F x)))=
      P.map (fun x=>(A x,B (F x))) ⊗ₘ L.comap Prod.snd measurable_snd := by
  exact nested_given_exterior_source hA hF K hK hB hC L (ae_of_ae_map hA.aemeasurable hL)

end IGBlueprint.Lib.N22_1
