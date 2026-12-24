import IGBlueprint.Lib.N14_1Law

/-!
# Node 14.1: kernel tools for the left conditional law of the pair

* `given_kernel_congr`, `given_fst`, `given_map`: a kernel may be changed on a null set of the
  conditioning law, reduced to a first coordinate, and the space may be pushed forward.

The clause itself, `pair_given_left`, is in `Lib/N14_1PairReads`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

section Generic

variable {Ω Ω' X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z]

theorem given_kernel_congr {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K K' : X → Measure Y}
    (h : Given P F G K) (hK : ∀ᵐ x ∂P.map F, K x = K' x) : Given P F G K' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3.congr hK, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h4, hK] with x hx he
    rw [← he]; exact hx
  · rw [h5 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map h1 hK] with ω hω
    rw [hω]

theorem given_fst {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {H : Ω → Z}
    {K : X → Measure (Y × Z)} (h : Given P F (fun ω => (G ω, H ω)) K) :
    Given P F G (fun x => (K x).map Prod.fst) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, measurable_fst.comp_aemeasurable h2,
    (Measure.measurable_map _ measurable_fst).comp_aemeasurable h3, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h4] with x hx
    haveI := hx
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  · have e : {ω | F ω ∈ A ∧ G ω ∈ B} = {ω | F ω ∈ A ∧ (G ω, H ω) ∈ B ×ˢ (univ : Set Z)} := by
      ext ω; simp
    rw [e, h5 A _ hA (hB.prod MeasurableSet.univ)]
    refine lintegral_congr fun ω => ?_
    · show K (F ω) (B ×ˢ univ) = (K (F ω)).map Prod.fst B
      rw [Measure.map_apply measurable_fst hB, ← Set.prod_univ]

theorem given_map {P : Measure Ω} {Φ : Ω → Ω'} (hΦ : Measurable Φ) {A : Ω' → X} {B : Ω' → Y}
    (hA : Measurable A) (hB : Measurable B) {K : X → Measure Y}
    (h : Given P (A ∘ Φ) (B ∘ Φ) K) : Given (P.map Φ) A B K := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  have hm : (P.map Φ).map A = P.map (A ∘ Φ) := Measure.map_map hA hΦ
  refine ⟨hA.aemeasurable, hB.aemeasurable, hm ▸ h3, hm ▸ h4, fun S T hS hT => ?_⟩
  have hST : MeasurableSet {z | A z ∈ S ∧ B z ∈ T} := (hA hS).inter (hB hT)
  rw [Measure.map_apply hΦ hST, Measure.restrict_map hΦ (hA hS)]
  have hK : AEMeasurable (fun z => K (A z) T) ((P.restrict (Φ ⁻¹' (A ⁻¹' S))).map Φ) := by
    have h0 : AEMeasurable (fun z => K (A z) T) (P.map Φ) :=
      (Measure.measurable_coe hT).comp_aemeasurable ((hm ▸ h3 : AEMeasurable K _).comp_measurable hA)
    refine h0.mono_measure ?_
    rw [← Measure.restrict_map hΦ (hA hS)]
    exact Measure.restrict_le_self
  rw [lintegral_map' hK hΦ.aemeasurable]
  exact h5 S T hS hT

end Generic

end IGBlueprint.Lib.N14_1
