import IGBlueprint.Lib.N14_1Law

/-!
# Node 14.1: the left conditional law of the pair

* `given_kernel_congr`, `given_fst`, `given_map`: a kernel may be changed on a null set of the
  conditioning law, reduced to a first coordinate, and the space may be pushed forward.
* **`pair_given_left`**: for `κ < 4` (and for `κ = 4` under the `Raywise` hypothesis of 5.3), the
  pair law of the two flow lines has the left clause of `Bichord`: given the right path `R`, the
  left path has law `shoreLaw k w (alongRay .left) R true false`.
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

/-- **The left clause of `Bichord` for the pair of flow lines.** -/
theorem pair_given_left {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) :
    Given (pairLaw k w) Prod.snd Prod.fst
      (fun y => shoreLaw k w (alongRay .left) y true false) := by
  obtain ⟨K2, hK2, hR2⟩ := (pair_reads hk hw h4).2
  have hL := measurable_pathL hk.1 hw.1
  have hR := measurable_pathR hk.1 hw.1
  have hlawR : ((w.more 0 2).field k).map (pathR k w) = chordal k (w.more 2 0) := by
    rw [← (pair_marginals hk.1 hw.1).2, pairLaw, Measure.map_map measurable_snd (hL.prodMk hR)]
    rfl
  have h1 := given_fst hK2
  have h2 := given_kernel_congr h1
    (K' := fun y => shoreLaw k w (alongRay .left) y true false) (by
      rw [hlawR] at hR2 ⊢
      filter_upwards [hR2, ae_right_path hk hw] with R hRR hgood
      exact holder_eq_shoreLaw hk.1 hw.1 hgood.1 hgood.2.1 hRR.1)
  exact given_map (hL.prodMk hR) measurable_snd measurable_fst h2

end IGBlueprint.Lib.N14_1
