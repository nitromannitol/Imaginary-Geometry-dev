import IGBlueprint.Lib.N22_1GaussianReader
import IGBlueprint.Lib.N22_1GivenProd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- Reinstating an independent real Lebesgue coordinate gives the
same conditional scalar Gaussian with the reader evaluated at the
unrestricted, shifted observation. -/
theorem given_shifted_gaussian_reader {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→H} (hA : Measurable A)
    {E : Ω→ℝ} (hE : Measurable E) (hInd : IndepFun A E P)
    {v : ℝ≥0} (hLaw : P.map E=gaussianReal 0 v)
    {R : H×ℝ→H} (hR : Measurable R) {r : H→ℝ} (hr : Measurable r)
    {Y : Ω×ℝ→ℝ} (hY : Y=ᵐ[P.prod volume] fun x=>r (R (A x.1,x.2))+E x.1) :
    Given (P.prod volume) (fun x=>R (A x.1,x.2)) Y (fun z=>gaussianReal (r z) v) := by
  let K : Kernel H ℝ := Kernel.const H (gaussianReal 0 v)
  have hG : Given P A E K := by
    refine ⟨hA.aemeasurable,hE.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
    intro B C hB hC
    simp only [K,Kernel.const_apply,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    change P (A⁻¹' B∩E⁻¹' C)=_
    rw [hInd.measure_inter_preimage_eq_mul B C hB hC,←Measure.map_apply hE hC,hLaw,mul_comm]
  let B (x : Ω×ℝ) := (A x.1,x.2)
  have hB : Measurable B := (hA.comp measurable_fst).prodMk measurable_snd
  have hBmap : (P.prod (volume : Measure ℝ)).map B=(P.map A).prod volume := by
    change (P.prod (volume : Measure ℝ)).map (Prod.map A id)=(P.map A).prod volume
    rw [←Measure.map_prod_map _ _ hA measurable_id,Measure.map_id]
  haveI : SigmaFinite ((P.prod (volume : Measure ℝ)).map B) := hBmap.symm ▸ inferInstance
  let L : Kernel (H×ℝ) ℝ := Kernel.const _ (gaussianReal 0 v)
  have hG' : Given (P.prod (volume : Measure ℝ)) B (E∘Prod.fst) L :=
    given_independent_prod hA hE K hG
  let S (z : (H×ℝ)×ℝ) := r (R z.1)+z.2
  have hS : Measurable S := ((hr.comp hR).comp measurable_fst).add measurable_snd
  let M : Kernel H ℝ := (Kernel.id ×ₖ K).map (fun z : H×ℝ=>r z.1+z.2)
  have hMmap : Measurable (fun z : H×ℝ=>r z.1+z.2) := (hr.comp measurable_fst).add measurable_snd
  letI : IsMarkovKernel M := Kernel.IsMarkovKernel.map _ hMmap
  have hM (z : H) : M z=gaussianReal (r z) v := by
    rw [Kernel.map_apply _ hMmap,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
      Measure.dirac_prod,Measure.map_map hMmap measurable_prodMk_left]
    change (gaussianReal 0 v).map (fun e=>r z+e)=_
    rw [gaussianReal_map_const_add,zero_add]
  have hK (z : H×ℝ) : (L z).map (fun e=>S (z,e))=M (R z) := by
    rw [hM]
    change (gaussianReal 0 v).map (fun e=>r (R z)+e)=_
    rw [gaussianReal_map_const_add,zero_add]
  have hOut := given_recode_sigmaFinite hB (hE.comp measurable_fst) hG' hR hS M (ae_of_all _ hK)
  have hOut' : Given (P.prod volume) (fun x=>R (A x.1,x.2))
      (fun x=>r (R (A x.1,x.2))+E x.1) (fun z=>gaussianReal (r z) v) :=
    N20_0.given_kernel_congr hOut (ae_of_all _ hM)
  exact RMk.given_congr hOut' EventuallyEq.rfl hY.symm

end IGBlueprint.Lib.N22_1
