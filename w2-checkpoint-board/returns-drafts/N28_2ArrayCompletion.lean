import IGBlueprint.Lib.N28_2HelperCoupling
import IGBlueprint.Lib.N28_2DependentArray
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint

namespace IGBlueprint.Lib.N28_2

/-- Sampling a Markov kernel from a measurable read and then
retaining only that read and the sample gives the actual product
of the read law and the same kernel. -/
theorem map_comap_compProd {X H Z : Type*} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (F : X→H) (hF : Measurable F)
    (K : Kernel H Z) [IsMarkovKernel K] :
    (P⊗ₘ(K.comap F hF)).map (fun y=>(F y.1,y.2))=(P.map F)⊗ₘ K := by
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply ((hF.comp measurable_fst).prodMk measurable_snd) (hS.prod hT)]
  rw [show (fun y : X×Z=>(F y.1,y.2)) ⁻¹' (S×ˢT)=(F ⁻¹' S)×ˢT by rfl]
  rw [Measure.compProd_apply_prod (hF hS) hT,Measure.compProd_apply_prod hS hT]
  simp only [Kernel.comap_apply]
  exact (setLIntegral_map hS (K.measurable_coe hT) hF).symm

/-- Complete the original field first and then use the fixed full
ordinary-array kernels. The original receiver marginal is kept,
all complete helper samples belong to a single completed field,
and their array law is dominated by the genuine reference array. -/
theorem complete_field_then_array {X H A Z : Type*} [MeasurableSpace X] [MeasurableSpace H]
    [MeasurableSpace A] [MeasurableEq A] [StandardBorelSpace H] [Nonempty H] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (ν : Measure H) [IsProbabilityMeasure ν]
    (F : X→A) (hF : Measurable F) (G : H→A) (hG : Measurable G)
    (hAC : P.map F≪ν.map G) (K : ℕ→Kernel H Z) [∀ n,IsMarkovKernel (K n)] :
    let Q := P⊗ₘ((condDistrib id G ν).comap F hF)
    let L := arrayKernel K
    let T := Q⊗ₘ(L.comap Prod.snd measurable_snd)
    IsProbabilityMeasure T ∧ T.map (fun y=>y.1.1)=P ∧
      T.map (fun y=>(y.1.2,y.2))≪ν⊗ₘ L ∧
      ∀ᵐ y∂T,G y.1.2=F y.1.1 := by
  intro Q L T
  obtain ⟨hQ,hQfst,hQsnd,hMatch⟩ := reference_kernel_ac hF hG hAC
  letI : IsProbabilityMeasure Q := hQ
  have hTfst : T.map Prod.fst=Q := Measure.fst_compProd _ _
  have hmap : T.map (fun y=>(y.1.2,y.2))=(Q.map Prod.snd)⊗ₘ L :=
    map_comap_compProd Q Prod.snd measurable_snd L
  refine ⟨inferInstance,?_,?_,?_⟩
  · rw [show (fun y : (X×H)×(ℕ→Z)=>y.1.1)=Prod.fst∘Prod.fst from rfl,
      ←Measure.map_map measurable_fst measurable_fst,hTfst,hQfst]
  · rw [hmap]
    exact hQsnd.compProd_left L
  · exact ae_of_ae_map measurable_fst.aemeasurable (hTfst.symm ▸ hMatch)

/-- The completed reference field reads the actual retained field.
Consequently all conditional laws of this read given the original
receiver record survive the completion, including the complementary
Gaussian law used in the shrinking bank trials. -/
theorem given_retained_completion {Ω A H X : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace H] [Nonempty H] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure (Ω×X)} [IsProbabilityMeasure Q]
    (hQP : Q.map Prod.fst=P) {R : Ω→A} {H₀ : Ω→H} {G : X→H}
    (hR : Measurable R) (hH : Measurable H₀) (hG : Measurable G)
    {K : A→Measure H} (hK : Given P R H₀ K)
    (hAgree : ∀ᵐ y∂Q,G y.2=H₀ y.1) : Given Q (R∘Prod.fst) (G∘Prod.snd) K := by
  obtain ⟨κ,hκ,hEq,hLaw⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have hR' : Measurable (R∘(Prod.fst : Ω×X→Ω)) := hR.comp measurable_fst
  have hG' : Measurable (G∘(Prod.snd : Ω×X→X)) := hG.comp measurable_snd
  have hRlaw : Q.map (R∘Prod.fst)=P.map R := by rw [←Measure.map_map hR measurable_fst,hQP]
  have hJoint : Q.map (fun y=>(R y.1,G y.2))=P.map (fun y=>(R y,H₀ y)) := by
    rw [Measure.map_congr (hAgree.mono fun y hy=>Prod.ext rfl hy)]
    change Q.map ((fun x=>(R x,H₀ x))∘Prod.fst)=_
    rw [←Measure.map_map (hR.prodMk hH) measurable_fst,hQP]
  have hGiven : Given Q (R∘Prod.fst) (G∘Prod.snd) κ := N21_2.given_of_compProd_ae
    hR'.aemeasurable hG'.aemeasurable κ (by rw [hJoint,hRlaw,←hLaw])
  exact N20_0.given_kernel_congr hGiven (hRlaw.symm ▸ hEq)

end IGBlueprint.Lib.N28_2
