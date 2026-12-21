import IGBlueprint.Lib.N21_2CutCoupling

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- Conditional laws persist through a mixture when the second
conditioning record retains the mixing parameter as needed. -/
theorem given_compProd_mix {A B H Y : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace H] [MeasurableSpace Y] {μ : Measure A} [IsFiniteMeasure μ]
    {κ : Kernel A B} [IsMarkovKernel κ]
    {R : A×B→H} {G : A×B→Y} (hR : Measurable R) (hG : Measurable G)
    (K : Kernel H Y) [IsMarkovKernel K]
    (h : ∀ᵐ a∂μ,Given (κ a) (fun b=>R (a,b)) (fun b=>G (a,b)) K) :
    Given (μ ⊗ₘ κ) R G K := by
  refine ⟨hR.aemeasurable,hG.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro S T hS hT
  have hE : MeasurableSet {x : A×B | R x∈S ∧ G x∈T} := (hR hS).inter (hG hT)
  have hm : Measurable (fun x : A×B=>S.indicator (fun _=>K (R x) T) (R x)) := by
    exact ((K.measurable_coe hT).indicator hS).comp hR
  rw [Measure.compProd_apply hE,← lintegral_indicator (hR hS)]
  have heq : (R ⁻¹' S).indicator (fun x : A×B=>K (R x) T)=fun x=>S.indicator (fun _=>K (R x) T) (R x) := by
    funext x
    by_cases hx : R x∈S <;> simp [hx]
  rw [heq,Measure.lintegral_compProd hm]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  have hRa : Measurable (fun b : B=>R (a,b)) := hR.comp measurable_prodMk_left
  have hGa : Measurable (fun b : B=>G (a,b)) := hG.comp measurable_prodMk_left
  change (κ a) {b | R (a,b)∈S ∧ G (a,b)∈T}=_
  rw [ha.2.2.2.2 S T hS hT,← lintegral_indicator (hRa hS)]
  congr 1

end IGBlueprint.Lib.N21_2
