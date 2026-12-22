import IGBlueprint.Lib.N27_3FinPairDef
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 27.3: a reference sample for almost every field

`exists_ref`: if in the fibres of a record the law of a reading `𝒳` of the field is absolutely continuous with
respect to the reading `π` of a reference sample, and almost all reference samples have a property which does
not depend on the choice of the field with this reading, then almost surely there is a reference sample with the
same reading and with this property. The event under consideration need not be measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- An event on pairs which is null in the fibres of all points of an arbitrary set of records is null on
this set. -/
theorem ae_of_fibres {Ω S F : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace F] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : Ω → S} {h : Ω → F} {K : S → Measure F} (hK : Given P ρ h K)
    {B : Set (S × F)} (hB : MeasurableSet B) {p : Ω → Prop}
    (hp : ∀ᵐ x ∂P, p x → K (ρ x) {f | (ρ x, f) ∈ B} = 0) : ∀ᵐ x ∂P, p x → (ρ x, h x) ∉ B := by
  obtain ⟨hρ, hh, hKm, hKp, hrect⟩ := hK
  have hρm := hρ.measurable_mk
  -- a kernel which agrees with `K` for almost every record
  set K₁ : S → Measure F := hKm.mk K
  have hK₁ : Measurable K₁ := hKm.measurable_mk
  have hA : MeasurableSet {s | IsProbabilityMeasure (K₁ s)} := by
    have : {s | IsProbabilityMeasure (K₁ s)} = (fun s => K₁ s univ) ⁻¹' {1} := by
      ext s; exact ⟨fun h => h.1, fun h => ⟨h⟩⟩
    rw [this]; exact (Measure.measurable_coe MeasurableSet.univ).comp hK₁ (measurableSet_singleton _)
  have hae : ∀ᵐ s ∂P.map ρ, K₁ s = K s ∧ IsProbabilityMeasure (K₁ s) := by
    filter_upwards [hKm.ae_eq_mk, hKp] with s h1 h2
    have h3 : K₁ s = K s := h1.symm
    refine ⟨h3, ?_⟩
    rw [h3]; exact h2
  classical
  by_cases hF : Nonempty F
  swap
  · filter_upwards with x; exact absurd ⟨h x⟩ hF
  let κ : Kernel S F := ⟨fun s => if IsProbabilityMeasure (K₁ s) then K₁ s else Measure.dirac (Classical.arbitrary F),
    Measurable.ite hA hK₁ measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun s => by
    show IsProbabilityMeasure (if _ then _ else _)
    split_ifs with h1
    · exact h1
    · infer_instance⟩
  have hκe : ∀ᵐ s ∂P.map ρ, κ s = K s := by
    filter_upwards [hae] with s ⟨h1, h2⟩
    show (if _ then _ else _) = _
    rw [ite_eq_left h2]; exact h1
  have hκx : ∀ᵐ x ∂P, κ (ρ x) = K (ρ x) := ae_of_ae_map hρ hκe
  have hprob : IsProbabilityMeasure (P.map ρ) := (Measure.isProbabilityMeasure_map_iff hρ).2 inferInstance
  -- the joint law
  have hj : P.map (fun x => (ρ x, h x)) = (P.map ρ).compProd κ := by
    have hprob2 : IsProbabilityMeasure (P.map fun x => (ρ x, h x)) :=
      (Measure.isProbabilityMeasure_map_iff (hρ.prodMk hh)).2 inferInstance
    refine Measure.ext_prod fun {A C} hA hC => ?_
    rw [Measure.map_apply_of_aemeasurable (hρ.prodMk hh) (hA.prod hC), Measure.compProd_apply_prod hA hC,
      Measure.restrict_map_of_aemeasurable hρ hA, lintegral_map' (κ.measurable_coe hC).aemeasurable
        (hρ.mono_measure Measure.restrict_le_self)]
    refine (hrect A C hA hC).trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [hκx] with x hx
    rw [hx]
  set φ : S → ℝ≥0∞ := fun s => κ s (Prod.mk s ⁻¹' B)
  have hφ : Measurable φ := Kernel.measurable_kernel_prodMk_left hB
  set Z : Set S := φ ⁻¹' {0}
  have hZ : MeasurableSet Z := hφ (measurableSet_singleton 0)
  have hnull : P.map (fun x => (ρ x, h x)) (B ∩ Prod.fst ⁻¹' Z) = 0 := by
    rw [hj, Measure.compProd_apply (hB.inter (measurable_fst hZ)), lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left (hB.inter (measurable_fst hZ)))]
    refine Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Z
    · exact measure_mono_null (fun f hf => hf.1) (show φ s = 0 from hs)
    · have : Prod.mk s ⁻¹' (B ∩ Prod.fst ⁻¹' Z) = ∅ := by
        ext f; simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false]
        exact fun h1 => hs h1.2
      show κ s _ = 0
      rw [this, measure_empty]
  have h1 := ae_of_ae_map (hρ.prodMk hh) (measure_eq_zero_iff_ae_notMem.1 hnull)
  filter_upwards [h1, hp, hκx] with x h2 h3 h4 h5 h6
  refine h2 ⟨h6, ?_⟩
  show κ (ρ x) (Prod.mk (ρ x) ⁻¹' B) = 0
  rw [h4]; exact h3 h5

/-- **A reference sample for almost every field.** -/
theorem exists_ref {Ω S F Y G : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace F]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Ω → S} {h : Ω → F} {K : S → Measure F} (hK : Given P ρ h K)
    {𝒳 : S × F → Y} (hX : Measurable 𝒳) {Q : Measure G} [IsProbabilityMeasure Q] {π : G → Y} (hπ : Measurable π)
    {A : Set ((S × F) × G)} (hA : MeasurableSet A) {p : Ω → Prop}
    (hp : ∀ᵐ x ∂P, p x → (K (ρ x)).map (fun f => 𝒳 (ρ x, f)) ≪ Q.map π ∧
      ∀ᵐ g ∂Q, ∀ f, 𝒳 (ρ x, f) = π g → ((ρ x, f), g) ∈ A) :
    ∀ᵐ x ∂P, p x → ∃ g, π g = 𝒳 (ρ x, h x) ∧ ((ρ x, h x), g) ∈ A := by
  have hQ : IsProbabilityMeasure (Q.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  set κ : Kernel Y G := condDistrib id π Q
  have hj : (Q.map π).compProd κ = Q.map fun g => (π g, g) := compProd_map_condDistrib hπ.aemeasurable aemeasurable_id
  -- samples with the wanted reading and property
  set A' : Set ((S × F) × G) := A ∩ {w | π w.2 = 𝒳 w.1}
  have hA' : MeasurableSet A' := hA.inter (measurableSet_eq_fun (hπ.comp measurable_snd) (hX.comp measurable_fst))
  set κ' : Kernel (S × F) G := κ.comap 𝒳 hX
  set B : Set (S × F) := {w | κ' w (Prod.mk w ⁻¹' A') = 1}ᶜ
  have hB : MeasurableSet B :=
    ((Kernel.measurable_kernel_prodMk_left hA') (measurableSet_singleton 1)).compl
  have h1 := ae_of_fibres hK hB (p := p) (by
    filter_upwards [hp] with x hx h1
    obtain ⟨h2, h3⟩ := hx h1
    -- conditioning the reference sample on its reading
    have h4 : ∀ᵐ w ∂(Q.map π).compProd κ, π w.2 = w.1 ∧ ∀ f, 𝒳 (ρ x, f) = w.1 → ((ρ x, f), w.2) ∈ A := by
      obtain ⟨N, hN, hN0, hN1⟩ : ∃ N : Set G, MeasurableSet N ∧ Q N = 0 ∧
          ∀ g ∉ N, ∀ f, 𝒳 (ρ x, f) = π g → ((ρ x, f), g) ∈ A :=
        ⟨toMeasurable Q _, measurableSet_toMeasurable _ _, by rw [measure_toMeasurable]; exact h3,
          fun g hg => by
            by_contra h5; exact hg (subset_toMeasurable _ _ h5)⟩
      have h5 : ∀ᵐ w ∂(Q.map π).compProd κ, π w.2 = w.1 ∧ w.2 ∉ N := by
        have hj' : (Q.map π).compProd κ = Q.map fun g => (π g, id g) := hj
        rw [hj', ae_map_iff (p := fun w : Y × G => π w.2 = w.1 ∧ w.2 ∉ N) (hπ.prodMk (measurable_id (α := G))).aemeasurable ((measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).inter
          (measurable_snd hN.compl))]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with g hg using ⟨rfl, hg⟩
      filter_upwards [h5] with w ⟨h6, h7⟩
      exact ⟨h6, fun f hf => hN1 _ h7 f (hf.trans h6.symm)⟩
    have h5 := Measure.ae_ae_of_ae_compProd h4
    have h6 := h2.ae_le h5
    have hm : AEMeasurable (fun f => 𝒳 (ρ x, f)) (K (ρ x)) := (hX.comp measurable_prodMk_left).aemeasurable
    refine measure_mono_null (fun f (hf : (ρ x, f) ∈ B) => ?_) (ae_iff.1 (ae_of_ae_map hm h6))
    intro h7
    refine hf ?_
    show κ (𝒳 (ρ x, f)) (Prod.mk (ρ x, f) ⁻¹' A') = 1
    rw [← prob_compl_eq_zero_iff (measurable_prodMk_left hA')]
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 h7)
    intro h8
    exact hg ⟨h8.2 f rfl, h8.1⟩)
  filter_upwards [h1] with x h2 h3
  have h4 : κ' (ρ x, h x) (Prod.mk (ρ x, h x) ⁻¹' A') = 1 := not_not.1 (h2 h3)
  have h5 : (Prod.mk (ρ x, h x) ⁻¹' A').Nonempty := nonempty_of_measure_ne_zero (by rw [h4]; exact one_ne_zero)
  obtain ⟨g, hg1, hg2⟩ := h5
  exact ⟨g, hg2, hg1⟩

end IGBlueprint.Lib.N27_3Fin
