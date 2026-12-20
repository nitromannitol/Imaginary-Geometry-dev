import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

/-- For a sigma-finite observation marginal, the rectangle formulation
of a given law identifies the entire observation/field joint measure. -/
theorem given_sigmaFinite_pair {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K) :
    P.map (fun x=>(H x,F x))=P.map H ⊗ₘ K := by
  let μ := P.map H
  let Q := P.map (fun x=>(H x,F x))
  let B (i : ℕ) := (spanningSets μ i) ×ˢ (univ : Set Y)
  have hBU : ⋃ i,B i=univ := by
    ext x
    have h : x.1∈⋃ i,spanningSets μ i := by rw [iUnion_spanningSets];trivial
    obtain ⟨i,hi⟩ := mem_iUnion.1 h
    exact ⟨fun _=>trivial,fun _=>mem_iUnion.2 ⟨i,hi,mem_univ _⟩⟩
  have hf i : Q (B i)≠∞ := by
    change P.map (fun x=>(H x,F x)) (spanningSets μ i×ˢ univ)≠∞
    rw [Measure.map_apply (hH.prodMk hF) ((measurableSet_spanningSets μ i).prod MeasurableSet.univ)]
    rw [mk_preimage_prod,preimage_univ,inter_univ]
    rw [←Measure.map_apply hH (measurableSet_spanningSets μ i)]
    exact (measure_spanningSets_lt_top μ i).ne
  refine Measure.ext_of_generateFrom_of_iUnion _ B generateFrom_prod.symm isPiSystem_prod hBU ?_ hf ?_
  · intro i
    exact ⟨spanningSets μ i,measurableSet_spanningSets μ i,univ,MeasurableSet.univ,rfl⟩
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    rw [Measure.map_apply (hH.prodMk hF) (hA.prod hB),Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (K.measurable_coe hB) hH]
    exact h.2.2.2.2 A B hA hB

/-- Tilting the value of a sigma-finite joint law changes the
conditional kernel by exactly the normalized tilt, while its
observation marginal acquires the conditional normalizing factor. -/
theorem given_intensity_tilt {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K)
    {d : Y→ℝ≥0∞} (hd : Measurable d)
    (hN0 : ∀ x,(∫⁻ y,d y∂K x)≠0) (hNt : ∀ x,(∫⁻ y,d y∂K x)≠∞) :
    let N := fun x=>∫⁻ y,d y∂K x
    let L := K.withDensity (fun x y=>d y/N x)
    let Q := P.withDensity (d∘F)
    IsMarkovKernel L ∧ Q.map H=(P.map H).withDensity N ∧ Given Q H F L := by
  intro N L Q
  have hNm : Measurable N := hd.lintegral_kernel
  have hD : Measurable (Function.uncurry fun x y=>d y/N x) :=
    (hd.comp measurable_snd).div (hNm.comp measurable_fst)
  have hL : IsMarkovKernel L := by
    constructor
    intro x
    constructor
    change L x univ=1
    rw [show L=K.withDensity (fun x y=>d y/N x) from rfl,Kernel.withDensity_apply _ hD,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' (N x)⁻¹ d (ENNReal.inv_ne_top.2 (show N x≠0 from hN0 x))]
    exact ENNReal.mul_inv_cancel (hN0 x) (hNt x)
  letI := hL
  let R (x : Ω) := (H x,F x)
  have hR : Measurable R := hH.prodMk hF
  have hmap : Q.map R=(P.map R).withDensity (d∘Prod.snd) := by
    ext A hA
    rw [Measure.map_apply hR hA,show Q=P.withDensity (d∘F) from rfl,withDensity_apply _ (hR hA),
      withDensity_apply _ hA,setLIntegral_map hA (hd.comp measurable_snd) hR]
    rfl
  have hpair : Q.map R=(P.map H).withDensity N ⊗ₘ L := by
    rw [hmap,given_sigmaFinite_pair hH hF h]
    rw [show L=K.withDensity (fun x y=>d y/N x) from rfl,Measure.withDensity_compProd_withDensity hNm hD]
    apply withDensity_congr_ae
    exact ae_of_all _ fun z=>by
      change d z.2=N z.1*(d z.2/N z.1)
      rw [div_eq_mul_inv,←mul_assoc, mul_comm (N z.1) (d z.2),mul_assoc,
        ENNReal.mul_inv_cancel (hN0 z.1) (hNt z.1),mul_one]
  have hQmap : Q.map H=(P.map H).withDensity N := by
    rw [show Q.map H=(Q.map R).map Prod.fst from (Measure.map_map measurable_fst hR).symm,hpair]
    exact Measure.fst_compProd _ _
  refine ⟨hL,hQmap,?_⟩
  haveI : SFinite (Q.map H) := by rw [hQmap];infer_instance
  rw [←hQmap] at hpair
  refine ⟨hH.aemeasurable,hF.aemeasurable,L.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have h := congrArg (fun ν : Measure (X×Y)=>ν (A×ˢ B)) hpair
  rw [Measure.map_apply hR (hA.prod hB),Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (L.measurable_coe hB) hH] at h
  exact h

end IGBlueprint.Lib.N22_1
