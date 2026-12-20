import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

/-- Disintegrating a countable mark and then the field gives the prescribed
posterior mixture on the smaller observation. -/
theorem posterior_mix {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω→A} {B : Ω→ℤ} {G : Ω→Y}
    (hF : AEMeasurable F P) (hB : AEMeasurable B P) (hG : AEMeasurable G P) :
    ∃ (ν : A→Measure ℤ) (K : A×ℤ→Measure Y),
      Given P F B ν ∧ Given P (fun x=>(F x,B x)) G K ∧
        Given P F G (fun z=>Measure.sum fun i=>ν z {i} • K (z,i)) := by
  let ν := condDistrib B F P
  let K := condDistrib G (fun x=>(F x,B x)) P
  let L := (ν ⊗ₖ K).map Prod.snd
  have hν := given_condDistrib hF hB
  have hK := given_condDistrib (hF.prodMk hB) hG
  have hFB := compProd_map_condDistrib hF hB
  have hFBG := compProd_map_condDistrib (hF.prodMk hB) hG
  have hEq : P.map (fun x=>(F x,B x,G x))=(P.map F) ⊗ₘ (ν ⊗ₖ K) := by
    have h := congrArg (Measure.map (MeasurableEquiv.prodAssoc : (A×ℤ)×Y ≃ᵐ A×ℤ×Y)) hFBG.symm
    rw [← hFB,Measure.compProd_assoc'] at h
    rw [AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      ((hF.prodMk hB).prodMk hG)] at h
    exact h
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ measurable_snd
  have hL : Given P F G L := by
    apply given_of_compProd_ae hF hG L
    apply ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨S,hS,T,hT,rfl⟩
      have hM := ((hF.prodMk hB).prodMk hG)
      have h := congrArg (fun Q : Measure (A×ℤ×Y)=>Q (S×ˢ(univ×ˢT))) hEq
      rw [Measure.map_apply_of_aemeasurable (hF.prodMk (hB.prodMk hG)) (hS.prod (MeasurableSet.univ.prod hT)),
        Measure.compProd_apply_prod hS (MeasurableSet.univ.prod hT)] at h
      rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hS.prod hT),
        Measure.compProd_apply_prod hS hT]
      have he : Prod.snd ⁻¹' T = (univ : Set ℤ) ×ˢ T := by ext x; simp
      have hf : (fun x => (F x, B x, G x)) ⁻¹' (S ×ˢ (univ ×ˢ T)) =
          (fun x => (F x,G x)) ⁻¹' (S ×ˢ T) := by ext x; simp
      simpa only [L,Kernel.map_apply _ measurable_snd,Measure.map_apply measurable_snd hT,he,hf] using h
    · simp
  have hsum (z : A) : L z=Measure.sum fun i=>ν z {i} • K (z,i) := by
    ext T hT
    rw [show L=(ν ⊗ₖ K).map Prod.snd from rfl,Kernel.map_apply _ measurable_snd,
      Measure.map_apply measurable_snd hT,show Prod.snd ⁻¹' T=univ×ˢT from by ext x; simp,
      Kernel.compProd_apply_prod MeasurableSet.univ hT,setLIntegral_univ,Measure.sum_apply _ hT]
    rw [lintegral_countable']
    congr 1
    funext i
    rw [Measure.smul_apply,smul_eq_mul,mul_comm]
  exact ⟨ν,K,hν,hK,N20_0.given_kernel_congr hL (ae_of_all _ hsum)⟩

end IGBlueprint.Lib.N22_1
