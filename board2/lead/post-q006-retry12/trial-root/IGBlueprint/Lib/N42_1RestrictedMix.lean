import IGBlueprint.Lib.N21_2GivenMix
import IGBlueprint.Lib.N21_2GivenPull

/-! Conditional laws at a retained branch combine through the prior
history kernel, with the branch restriction taken before each fiber
law. The restriction need not have positive probability in a fiber. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N42_1RestrictedMix

/-- Integrating over a measurable branch of a kernel product is exactly
integration over the corresponding restricted fibers. -/
theorem lintegral_branch {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [IsFiniteMeasure μ] {κ : Kernel A B} [IsMarkovKernel κ]
    {E : Set (A×B)} (hE : MeasurableSet E) {f : A×B→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in E,f x∂(μ ⊗ₘ κ))=∫⁻ a,∫⁻ b in Prod.mk a ⁻¹' E,f (a,b)∂κ a∂μ := by
  rw [←lintegral_indicator hE,Measure.lintegral_compProd (hf.indicator hE)]
  apply lintegral_congr
  intro a
  rw [←lintegral_indicator (measurable_prodMk_left hE)]
  rfl

/-- A conditional law valid in every retained prior-history fiber, with
one jointly measurable law kernel, is valid under their actual mixed
measure. This includes fibers in which the branch has zero mass. -/
theorem given_branch_mix {A B H Y : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace H] [MeasurableSpace Y] {μ : Measure A} [IsFiniteMeasure μ]
    {κ : Kernel A B} [IsMarkovKernel κ] {E : Set (A×B)} (hE : MeasurableSet E)
    {R : A×B→H} {G : A×B→Y} (hR : Measurable R) (hG : Measurable G)
    (K : Kernel H Y) [IsMarkovKernel K]
    (h : ∀ᵐ a∂μ,Given ((κ a).restrict (Prod.mk a ⁻¹' E)) (fun b=>R (a,b)) (fun b=>G (a,b)) K) :
    Given ((μ ⊗ₘ κ).restrict E) R G K := by
  refine ⟨hR.aemeasurable,hG.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro S T hS hT
  let C : Set (A×B) := {x | R x∈S ∧ G x∈T}
  have hC : MeasurableSet C := (hR hS).inter (hG hT)
  let f (x : A×B) := S.indicator (fun _=>K (R x) T) (R x)
  have hf : Measurable f := ((K.measurable_coe hT).indicator hS).comp hR
  have heq : (R ⁻¹' S).indicator (fun x : A×B=>K (R x) T)=f := by
    funext x
    by_cases hx : R x∈S <;> simp [f,hx]
  change ((μ ⊗ₘ κ).restrict E) C=∫⁻ x in R ⁻¹' S,K (R x) T∂(μ ⊗ₘ κ).restrict E
  rw [Measure.restrict_apply hC,Measure.compProd_apply (hC.inter hE),←lintegral_indicator (hR hS),heq,lintegral_branch hE hf]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  have hRa : Measurable (fun b : B=>R (a,b)) := hR.comp measurable_prodMk_left
  have hGa : Measurable (fun b : B=>G (a,b)) := hG.comp measurable_prodMk_left
  have hCa : MeasurableSet {b : B | R (a,b)∈S ∧ G (a,b)∈T} := (hRa hS).inter (hGa hT)
  change (κ a) ({b : B | R (a,b)∈S ∧ G (a,b)∈T} ∩ Prod.mk a ⁻¹' E)=_
  rw [←Measure.restrict_apply hCa,ha.2.2.2.2 S T hS hT,←lintegral_indicator (hRa hS)]
  congr 1
  funext b
  by_cases hb : R (a,b)∈S <;> simp [f,hb]

end IGBlueprint.Lib.N42_1RestrictedMix

#print axioms IGBlueprint.Lib.N42_1RestrictedMix.lintegral_branch
#print axioms IGBlueprint.Lib.N42_1RestrictedMix.given_branch_mix
