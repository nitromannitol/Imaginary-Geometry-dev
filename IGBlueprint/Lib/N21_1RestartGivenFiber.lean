import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Replace a conditional radial continuation by an independent mixture
whose field law agrees fiber by fiber with the actual field. -/
theorem given_of_fiberLaw {Ω X Y Z Γ : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace Γ] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {γ : Measure Γ} [IsProbabilityMeasure γ]
    {H : Ω → X} {R : Ω → Y} {K : X → Measure Y} (hG : Given P H R K)
    (hH : Measurable H) (hR : Measurable R)
    {F : Ω×Γ → Z} (hF : Measurable F) {f : X×Y×Γ → Z} (hf : Measurable f)
    {L : X → Measure (Y×Z)} (hL : Measurable L)
    (hLp : ∀ᵐ x ∂P.map H,IsProbabilityMeasure (L x))
    (hMix : ∀ᵐ x ∂P.map H,L x=((K x).prod γ).map (fun p => (p.1,f (x,p.1,p.2))))
    (hFiber : ∀ᵐ ω ∂P,γ.map (fun ξ => F (ω,ξ))=γ.map (fun ξ => f (H ω,R ω,ξ))) :
    Given (P.prod γ) (H ∘ Prod.fst) (fun p => (R p.1,F p)) L := by
  have hmap : (P.prod γ).map (H ∘ Prod.fst)=P.map H := by
    rw [← Measure.map_map hH measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨(hH.comp measurable_fst).aemeasurable,((hR.comp measurable_fst).prodMk hF).aemeasurable,hL.aemeasurable,hmap.symm ▸ hLp,?_⟩
  intro A B hA hB
  obtain ⟨κ,hκ,hκK,hjoint⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hG
  letI := hκ
  let G (p : X×Y) := γ {ξ | (p.2,f (p.1,p.2,ξ))∈B}
  have hGm : Measurable G := by
    let S : Set ((X×Y)×Γ) := {p | (p.1.2,f (p.1.1,p.1.2,p.2))∈B}
    have hS : MeasurableSet S := (measurable_fst.snd.prodMk (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))) hB
    exact measurable_measure_prodMk_left hS
  have hSec (ω : Ω) : γ {ξ | (R ω,F (ω,ξ))∈B}=(γ.map (fun ξ => F (ω,ξ))) (Prod.mk (R ω) ⁻¹' B) := by
    exact (Measure.map_apply (hF.comp (show Measurable (Prod.mk ω : Γ → Ω×Γ) from measurable_prodMk_left)) ((show Measurable (Prod.mk (R ω) : Z → Y×Z) from measurable_prodMk_left) hB)).symm
  have hSec' (ω : Ω) : G (H ω,R ω)=(γ.map (fun ξ => f (H ω,R ω,ξ))) (Prod.mk (R ω) ⁻¹' B) := by
    exact (Measure.map_apply (hf.comp (measurable_const (a := H ω) |>.prodMk (measurable_const (a := R ω) |>.prodMk measurable_id))) ((show Measurable (Prod.mk (R ω) : Z → Y×Z) from measurable_prodMk_left) hB)).symm
  have hleft : (P.prod γ) {p | H p.1∈A ∧ (R p.1,F p)∈B}=
      ∫⁻ ω,A.indicator (fun x => G (x,R ω)) (H ω) ∂P := by
    have hm : MeasurableSet {p : Ω×Γ | H p.1∈A ∧ (R p.1,F p)∈B} := ((hH.comp measurable_fst) hA).inter (((hR.comp measurable_fst).prodMk hF) hB)
    rw [Measure.prod_apply hm]
    apply lintegral_congr_ae
    filter_upwards [hFiber] with ω hω
    by_cases h : H ω∈A
    · simp only [indicator_of_mem h]
      change γ {ξ | H ω∈A ∧ (R ω,F (ω,ξ))∈B}=G (H ω,R ω)
      simp only [h,true_and]
      rw [hSec,hSec',hω]
    · simp [h]
  change (P.prod γ) {p | H p.1∈A ∧ (R p.1,F p)∈B}= _
  rw [hleft]
  let W (p : X×Y) := (A×ˢ (univ:Set Y)).indicator G p
  have hW : Measurable W := hGm.indicator (hA.prod MeasurableSet.univ)
  have hEq : (fun ω => A.indicator (fun x => G (x,R ω)) (H ω))=W ∘ (fun ω => (H ω,R ω)) := by
    funext ω; by_cases h : H ω∈A <;> simp [W,h]
  rw [hEq]
  change (∫⁻ ω,W (H ω,R ω) ∂P)=_
  rw [← lintegral_map hW (hH.prodMk hR),hjoint,Measure.lintegral_compProd hW]
  have hInt : ∀ᵐ x ∂P.map H, (∫⁻ y,W (x,y) ∂κ x)=A.indicator (fun x => L x B) x := by
    filter_upwards [hκK,hMix] with x hk hx
    by_cases h : x∈A
    · have hB' : MeasurableSet ((fun p : Y×Γ => (p.1,f (x,p.1,p.2))) ⁻¹' B) :=
        (measurable_fst.prodMk (hf.comp (measurable_const.prodMk measurable_id))) hB
      have hm : Measurable fun p : Y×Γ => (p.1,f (x,p.1,p.2)) := measurable_fst.prodMk (hf.comp (measurable_const.prodMk measurable_id))
      rw [indicator_of_mem h,hx,← hk,Measure.map_apply hm hB,Measure.prod_apply hB']
      apply lintegral_congr
      intro y
      simp [W,h,G]
      rfl
    · simp [W,h]
  rw [lintegral_congr_ae hInt,lintegral_indicator hA]
  have hLB : Measurable (fun x => L x B) := (Measure.measurable_coe hB).comp hL
  rw [setLIntegral_map hA hLB hH]
  rw [← lintegral_indicator (hH hA),← lintegral_indicator ((hH.comp measurable_fst) hA)]
  have he : ((H ∘ Prod.fst) ⁻¹' A).indicator (fun p : Ω×Γ => L (H p.1) B)=
      ((H ⁻¹' A).indicator (fun ω => L (H ω) B)) ∘ Prod.fst := by
    funext p; by_cases h : H p.1∈A <;> simp [h,Function.comp_def]
  change _ = ∫⁻ p : Ω×Γ,((H ∘ Prod.fst) ⁻¹' A).indicator (fun p : Ω×Γ => L (H p.1) B) p ∂P.prod γ
  rw [he]
  change _ = ∫⁻ p : Ω×Γ,((H ⁻¹' A).indicator (fun ω => L (H ω) B)) p.1 ∂P.prod γ
  have hm : Measurable ((H ⁻¹' A).indicator (fun ω => L (H ω) B)) := (hLB.comp hH).indicator (hH hA)
  rw [← lintegral_map hm measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

end IGBlueprint.Lib.N21_1Pair
