import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Recode a conditioning observation and change the fresh variable by
a map depending measurably on the old observation, provided the image
kernel depends only on the new record. -/
theorem given_recode_sigmaFinite {Ω X Y H Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace H] [MeasurableSpace Z]
    {P : Measure Ω} {F : Ω→X} {G : Ω→Y} (hF : Measurable F) (hG : Measurable G)
    [SigmaFinite (P.map F)] {K : Kernel X Y} [IsMarkovKernel K]
    (h : Given P F G K) {R : X→H} {S : X×Y→Z}
    (hR : Measurable R) (hS : Measurable S) (L : Kernel H Z) [IsMarkovKernel L]
    (hK : ∀ᵐ x∂P.map F,(K x).map (fun y=>S (x,y))=L (R x)) :
    Given P (R ∘ F) (fun x=>S (F x,G x)) L := by
  have hFG := given_sigmaFinite_pair hF hG h
  have hm := h.1.prodMk h.2.1
  have hOut : AEMeasurable (fun x=>S (F x,G x)) P := hS.comp_aemeasurable hm
  have hIn : AEMeasurable (R ∘ F) P := hR.comp_aemeasurable h.1
  refine ⟨hIn,hOut,L.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  let U : Set (X×Y) := {x | R x.1∈A ∧ S x∈B}
  have hU : MeasurableSet U := ((hR.comp measurable_fst) hA).inter (hS hB)
  change P ((fun x=>(F x,G x)) ⁻¹' U)=_
  rw [← Measure.map_apply_of_aemeasurable hm hU,hFG,Measure.compProd_apply hU]
  have hsec (x : X) : Measurable (fun y=>S (x,y)) := hS.comp measurable_prodMk_left
  have hL : Measurable (fun x : X=>L (R x) B) := (L.measurable_coe hB).comp hR
  have hEq : (∫⁻ x,K x (Prod.mk x ⁻¹' U) ∂P.map F)=
      ∫⁻ x in R ⁻¹' A,L (R x) B ∂P.map F := by
    rw [← lintegral_indicator (hR hA)]
    apply lintegral_congr_ae
    filter_upwards [hK] with x hKx
    by_cases hx' : R x∈A
    · have he : Prod.mk x ⁻¹' U=(fun y=>S (x,y)) ⁻¹' B := by ext y;simp [U,hx']
      rw [he,indicator_of_mem (show x∈R ⁻¹' A from hx'),← hKx,Measure.map_apply (hsec x) hB]
    · have he : Prod.mk x ⁻¹' U=∅ := by ext y;simp [U,hx']
      rw [he,measure_empty,indicator_of_notMem (show x∉R ⁻¹' A from hx')]
  rw [hEq,← lintegral_indicator (hR hA)]
  rw [lintegral_map' (hL.indicator (hR hA)).aemeasurable h.1]
  have he : (fun x=>(R ⁻¹' A).indicator (fun x=>L (R x) B) (F x))=((R ∘ F) ⁻¹' A).indicator (fun x=>L ((R ∘ F) x) B) := by
    funext x;by_cases hx : R (F x)∈A <;> simp [hx]
  rw [he]
  exact lintegral_indicator₀ (hIn.nullMeasurableSet_preimage hA) _

end IGBlueprint.Lib.N22_1
