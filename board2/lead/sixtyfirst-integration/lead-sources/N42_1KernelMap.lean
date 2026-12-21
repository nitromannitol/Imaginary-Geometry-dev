import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling

/-! Change the sampled variable by a jointly measurable transformation
whose parameter is the retained observation. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1KernelMap

/-- A parameter-dependent Borel map pushes forward the given conditional
law, retaining the same observation. The new law may have only an almost
surely measurable version. -/
theorem given_map_parameter {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} {L : X → Measure Z} (h : Given P F G K)
    {T : X × Y → Z} (hT : Measurable T)
    (hL : ∀ᵐ x ∂P.map F, (K x).map (fun y => T (x,y)) = L x) :
    Given P F (fun ω => T (F ω,G ω)) L := by
  obtain ⟨κ,hκ,hκe,hpair⟩ := N1_1.map_pair_eq_compProd h
  letI := hκ
  let η : Kernel X Z := Kernel.map (Kernel.deterministic id measurable_id ×ₖ κ) T
  haveI : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hT
  have hη (x : X) : η x = (κ x).map (fun y => T (x,y)) := by
    rw [show η = Kernel.map (Kernel.deterministic id measurable_id ×ₖ κ) T from rfl,
      Kernel.map_apply _ hT, Kernel.prod_apply, Kernel.deterministic_apply,
      Measure.dirac_prod, Measure.map_map hT measurable_prodMk_left]
    rfl
  let U : X × Y → X × Z := fun p => (p.1,T p)
  have hU : Measurable U := measurable_fst.prodMk hT
  have hmap : P.map (fun ω => (F ω,T (F ω,G ω))) = (P.map F) ⊗ₘ η := by
    have h1 : P.map (fun ω => (F ω,T (F ω,G ω))) =
        (P.map (fun ω => (F ω,G ω))).map U :=
      (AEMeasurable.map_map_of_aemeasurable hU.aemeasurable (h.1.prodMk h.2.1)).symm
    rw [h1,hpair]
    ext S hS
    rw [Measure.map_apply hU hS, Measure.compProd_apply (hS.preimage hU),
      Measure.compProd_apply hS]
    apply lintegral_congr
    intro x
    have hTx : Measurable (fun y : Y => T (x,y)) := hT.comp measurable_prodMk_left
    have hSx : MeasurableSet ((Prod.mk x : Z → X × Z) ⁻¹' S) :=
      hS.preimage measurable_prodMk_left
    rw [hη x,Measure.map_apply hTx hSx]
    rfl
  have hηL : η =ᵐ[P.map F] L := by
    filter_upwards [hκe,hL] with x hx he
    change η x = L x
    rwa [hη x,hx]
  exact N20_0.given_kernel_congr
    (N21_2.given_of_compProd_ae h.1 (hT.comp_aemeasurable (h.1.prodMk h.2.1)) η hmap) hηL

end IGBlueprint.Lib.N42_1KernelMap

#print axioms IGBlueprint.Lib.N42_1KernelMap.given_map_parameter
