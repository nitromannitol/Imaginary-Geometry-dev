import IGBlueprint.Lib.N22_1CandidateLaw
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! A single reference experiment, disintegrated over the common
actual retained field, serves both prescribed marginal rays. The
sample space of the prescribed pair need not be standard Borel. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5CommonCompletion

/-- The auxiliary marginal obtained by sampling a common reference
kernel using a dominated retained-field read is dominated by the
reference experiment itself. -/
theorem completion_marginal_ac {Ω A X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure A} [IsProbabilityMeasure Q] {read : Ω→X} {ref : A→X}
    (hRead : Measurable read) (hRef : Measurable ref) (hAC : P.map read≪Q.map ref) :
    (P ⊗ₘ (condDistrib id ref Q).comap read hRead).map Prod.snd≪Q := by
  let K := condDistrib id ref Q
  have hJoint : (P ⊗ₘ K.comap read hRead).map (fun z=>(read z.1,z.2))=(P.map read) ⊗ₘ K := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf ((hRead.comp measurable_fst).prodMk measurable_snd),
      Measure.lintegral_compProd (hf.comp ((hRead.comp measurable_fst).prodMk measurable_snd)),
      Measure.lintegral_compProd hf]
    let g (r : X) := ∫⁻ a,f (r,a)∂K r
    have hg : Measurable g := Measurable.lintegral_kernel_prod_right' (κ:=K) hf
    change (∫⁻ ω,g (read ω)∂P)=∫⁻ r,g r∂P.map read
    exact (lintegral_map hg hRead).symm
  have hK : (Q.map ref) ⊗ₘ K=Q.map (fun a=>(ref a,a)) :=
    compProd_map_condDistrib hRef.aemeasurable measurable_id.aemeasurable
  have hDom : (P.map read) ⊗ₘ K≪(Q.map ref) ⊗ₘ K := hAC.compProd_left K
  have hSnd : (((P.map read) ⊗ₘ K).map Prod.snd)=(P ⊗ₘ K.comap read hRead).map Prod.snd := by
    rw [←hJoint,Measure.map_map measurable_snd ((hRead.comp measurable_fst).prodMk measurable_snd)]
    rfl
  have hSndRef : (((Q.map ref) ⊗ₘ K).map Prod.snd)=Q := by
    rw [hK,Measure.map_map measurable_snd (hRef.prodMk measurable_id),Measure.map_id]
  rw [←hSnd,←hSndRef]
  exact hDom.map measurable_snd

/-- Both marginal probability-one assertions have a common auxiliary
witness whenever the original two retained-field reads agree. The
conclusion uses the original probability, and the two good predicates
may depend on the original sample and be arbitrary AE predicates. -/
theorem ae_same_completion {Ω A X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] (L : Kernel X A) [IsMarkovKernel L]
    {r₁ r₂ : Ω→X} (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    {Good₁ Good₂ : Ω→A→Prop}
    (h₁ : ∀ᵐ z∂P ⊗ₘ L.comap r₁ hr₁,Good₁ z.1 z.2)
    (h₂ : ∀ᵐ z∂P ⊗ₘ L.comap r₂ hr₂,Good₂ z.1 z.2) :
    ∀ᵐ ω∂P,r₁ ω=r₂ ω→∃ a,Good₁ ω a ∧ Good₂ ω a := by
  have h₁' := Measure.ae_ae_of_ae_compProd h₁
  have h₂' := Measure.ae_ae_of_ae_compProd h₂
  filter_upwards [h₁',h₂'] with ω hω₁ hω₂ he
  change ∀ᵐ a∂L (r₁ ω),Good₁ ω a at hω₁
  change ∀ᵐ a∂L (r₂ ω),Good₂ ω a at hω₂
  rw [←he] at hω₂
  exact (hω₁.and hω₂).exists

end IGBlueprint.Lib.N27_5CommonCompletion

#print axioms IGBlueprint.Lib.N27_5CommonCompletion.completion_marginal_ac
#print axioms IGBlueprint.Lib.N27_5CommonCompletion.ae_same_completion
