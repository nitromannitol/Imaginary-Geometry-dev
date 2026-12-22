import IGBlueprint.Lib.N25_6GivenFiberSupport
import IGBlueprint.Lib.N22_1GivenRecodeSigma
import IGBlueprint.Lib.N22_1SigmaKernelUnique

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1

/-- Identify the conditional image of the entire experiment under a
history-dependent read. Measurability is needed only on the actual
joint law; the same exceptional set works for the full image law. -/
theorem given_fiber_read {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Nonempty Y] [Nonempty Z] [StandardBorelSpace Z]
    {P : Measure (X×Y)} [SigmaFinite (P.map Prod.fst)]
    {K : Kernel X Y} {L : Kernel X Z} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P Prod.fst Prod.snd K) {r : X×Y→Z}
    (hL : Given P Prod.fst r L) :
    ∀ᵐ x∂P.map Prod.fst,AEMeasurable (fun y=>r (x,y)) (K x) ∧
      (K x).map (fun y=>r (x,y))=L x := by
  let r' := hL.2.1.mk r
  have hr' : Measurable r' := hL.2.1.measurable_mk
  let M : Kernel X Z := (Kernel.id ×ₖ K).map r'
  have hM (x : X) : M x=(K x).map (fun y=>r' (x,y)) := by
    rw [Kernel.map_apply _ hr',Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
      Measure.map_map hr' measurable_prodMk_left]
    rfl
  letI : IsMarkovKernel M := ⟨fun x=>by
    rw [hM]
    exact (Measure.isProbabilityMeasure_map_iff (hr'.comp measurable_prodMk_left).aemeasurable).2 inferInstance⟩
  have hM' : Given P Prod.fst r' M := by
    simpa only [Function.id_comp] using given_recode_sigmaFinite measurable_fst measurable_snd hK
      measurable_id hr' M (ae_of_all _ fun x=>(hM x).symm)
  have hL' : Given P Prod.fst r' L := RMk.given_congr hL (ae_of_all _ fun _=>rfl) hL.2.1.ae_eq_mk
  have he := given_sigmaFinite_kernel_unique measurable_fst hr' M L hM' hL'
  have hP : P=P.map Prod.fst ⊗ₘ K := by
    simpa only [Prod.eta,Measure.map_id'] using given_sigmaFinite_pair measurable_fst measurable_snd hK
  have hAE : ∀ᵐ x∂P.map Prod.fst,∀ᵐ y∂K x,r (x,y)=r' (x,y) := by
    have h : ∀ᵐ z∂P,r z=r' z := hL.2.1.ae_eq_mk
    have h' : ∀ᵐ z∂(P.map Prod.fst ⊗ₘ K),r z=r' z := by rwa [←hP]
    exact Measure.ae_ae_of_ae_compProd h'
  filter_upwards [he,hAE] with x hx hxy₀
  have hxy : (fun y=>r (x,y)) =ᵐ[K x] (fun y=>r' (x,y)) := hxy₀
  exact ⟨((hr'.comp measurable_prodMk_left).aemeasurable).congr hxy.symm,
    (Measure.map_congr hxy).trans ((hM x).symm.trans hx)⟩

end IGBlueprint.Lib.N25_6
