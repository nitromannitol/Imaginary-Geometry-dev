import IGBlueprint.Lib.N79_1FobTxt
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N27_5BankProper
import IGBlueprint.Lib.N29_7TerminalLimit

/-!
# Node 79.1, second line: the conditional characters go over to a smaller observation

`tower_push`: a formula for a conditional expectation given a large σ-algebra, which is a function of a smaller observation on an event of this observation, holds for the smaller
observation, and then for the law of the triple.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- The conditional expectation on the image space, read on the sample. -/
theorem condExp_push {Ω Z C : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Z}
    (hT : Measurable T) {S : Z → C} (hS : Measurable S) {f : Z → ℂ} (hf : Integrable f (P.map T)) :
    ∀ᵐ k ∂P, condExp (readSigma (P.map T) S) (P.map T) f (T k) = condExp (MeasurableSpace.comap (S ∘ T) inferInstance) P (f ∘ T) k := by
  have iμ : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have h1 := ae_of_ae_map hT.aemeasurable (N29_7.Limit.condExp_readSigma_comap (P := P.map T) hS f hf)
  have hle : MeasurableSpace.comap (S ∘ T) inferInstance ≤ mΩ := (hS.comp hT).comap_le
  have hleS : MeasurableSpace.comap S inferInstance ≤ (inferInstance : MeasurableSpace Z) := hS.comap_le
  set g : Z → ℂ := condExp (MeasurableSpace.comap S inferInstance) (P.map T) f with hg
  have hgm : StronglyMeasurable[MeasurableSpace.comap S inferInstance] g := stronglyMeasurable_condExp
  have hgi : Integrable g (P.map T) := integrable_condExp
  have hTm : @Measurable Ω Z (MeasurableSpace.comap (S ∘ T) inferInstance) (MeasurableSpace.comap S inferInstance) T := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨B, hB, rfl⟩
  have h2 : (g ∘ T) =ᵐ[P] condExp (MeasurableSpace.comap (S ∘ T) inferInstance) P (f ∘ T) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hf.comp_measurable hT) (fun _ _ _ => (hgi.comp_measurable hT).integrableOn) ?_
      (hgm.comp_measurable hTm).aestronglyMeasurable
    rintro A ⟨B, hB, rfl⟩ -
    have e : (S ∘ T) ⁻¹' B = T ⁻¹' (S ⁻¹' B) := rfl
    have e1 := setIntegral_map (hS hB) hgi.aestronglyMeasurable hT.aemeasurable
    have e2 := setIntegral_map (hS hB) hf.aestronglyMeasurable hT.aemeasurable
    rw [e]
    calc ∫ x in T ⁻¹' (S ⁻¹' B), (g ∘ T) x ∂P = ∫ y in S ⁻¹' B, g y ∂P.map T := e1.symm
      _ = ∫ y in S ⁻¹' B, f y ∂P.map T := setIntegral_condExp hleS hf ⟨B, hB, rfl⟩
      _ = _ := e2
  filter_upwards [h1, h2] with k h3 h4
  rw [h3]; exact h4

/-- **From the large observation to the law of the triple.** -/
theorem tower_push {Ω Z C : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace C] [StandardBorelSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : StdAe P) {T : Ω → Z} (hT : Measurable T) {S : Z → C} (hS : Measurable S) (hG : G ≤ mΩ)
    (hSG : MeasurableSpace.comap (S ∘ T) inferInstance ≤ G) {f : Z → ℂ} (hf : Integrable f (P.map T)) {E : Set C} (hE : MeasurableSet E) {R : Z → ℂ}
    {O : Set Ω} (hO : ∀ᵐ k ∂P, k ∈ O) (hR : ∀ x ∈ O, ∀ y ∈ O, S (T x) = S (T y) → R (T x) = R (T y))
    (h : ∀ᵐ k ∂P, S (T k) ∈ E → condExp G P (f ∘ T) k = R (T k)) :
    ∀ᵐ k ∂P, S (T k) ∈ E → condExp (readSigma (P.map T) S) (P.map T) f (T k) = R (T k) := by
  have hle : MeasurableSpace.comap (S ∘ T) inferInstance ≤ mΩ := (hS.comp hT).comap_le
  have hEm : MeasurableSet[MeasurableSpace.comap (S ∘ T) inferInstance] ((S ∘ T) ⁻¹' E) := ⟨E, hE, rfl⟩
  set Q : Ω → ℂ := condExp G P (f ∘ T) with hQ
  have hQi : Integrable Q P := integrable_condExp
  set I : Ω → ℂ := ((S ∘ T) ⁻¹' E).indicator Q with hI
  have hIm : AEMeasurable I P := (hQi.indicator (hle _ hEm)).aemeasurable
  set O' : Set Ω := {k | k ∈ O ∧ (S (T k) ∈ E → Q k = R (T k))} with hO'
  obtain ⟨g, hg, hgI⟩ := N26_1Fin.inj_factor hP (hS.comp hT).aemeasurable hIm (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    (E := O') (hO.and h) fun x hx y hy hxy => by
      by_cases hxE : S (T x) ∈ E
      · have hyE : S (T y) ∈ E := by rw [show S (T y) = S (T x) from hxy.symm]; exact hxE
        rw [hI, indicator_of_mem (show x ∈ (S ∘ T) ⁻¹' E from hxE), indicator_of_mem (show y ∈ (S ∘ T) ⁻¹' E from hyE), hx.2 hxE, hy.2 hyE]
        exact hR x hx.1 y hy.1 hxy
      · have hyE : S (T y) ∉ E := by rw [show S (T y) = S (T x) from hxy.symm]; exact hxE
        rw [hI, indicator_of_notMem (show x ∉ (S ∘ T) ⁻¹' E from hxE), indicator_of_notMem (show y ∉ (S ∘ T) ⁻¹' E from hyE)]
  have k1 : condExp (MeasurableSpace.comap (S ∘ T) inferInstance) P I =ᵐ[P] I := by
    refine condExp_of_aestronglyMeasurable' hle ⟨g ∘ (S ∘ T), ?_, hgI⟩ (hQi.indicator (hle _ hEm))
    exact (hg.comp (comap_measurable (S ∘ T))).stronglyMeasurable
  have k2 : condExp (MeasurableSpace.comap (S ∘ T) inferInstance) P I =ᵐ[P] ((S ∘ T) ⁻¹' E).indicator (condExp (MeasurableSpace.comap (S ∘ T) inferInstance) P Q) := condExp_indicator hQi hEm
  have k3 : condExp (MeasurableSpace.comap (S ∘ T) inferInstance) P Q =ᵐ[P] condExp (MeasurableSpace.comap (S ∘ T) inferInstance) P (f ∘ T) := condExp_condExp_of_le hSG hG
  filter_upwards [k1, k2, k3, condExp_push hT hS hf, h] with k h1 h2 h3 h4 h5 hk
  have hk' : k ∈ (S ∘ T) ⁻¹' E := hk
  rw [h4, ← h3, ← h5 hk]
  rw [h2, hI, indicator_of_mem hk', indicator_of_mem hk'] at h1
  exact h1

end IGBlueprint.Lib.N79_1Fob
