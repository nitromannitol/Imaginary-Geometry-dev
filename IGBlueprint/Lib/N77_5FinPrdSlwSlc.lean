import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# 77.5, `SecondLaw`: a point known from two independent observations

`slice`: if `ω` is known, on a Borel set of full measure, from the two independent observations `t ω` and `r ω`, then an almost sure property of `ω` can be
read for almost every fixed value of `r`, as a property of the value of `t`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N77_5FinPrd.Slw

variable {Ω S U : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace U]
  [StandardBorelSpace U]

theorem slice [Nonempty Ω] {μ : Measure Ω} {t : Ω → S} {r : Ω → U} (ht : Measurable t) (hr : Measurable r) {α : Measure S} {ρ : Measure U}
    [IsProbabilityMeasure α] [IsProbabilityMeasure ρ] (hl : μ.map (fun ω => (t ω, r ω)) = α.prod ρ) {G : Set Ω} (hG : MeasurableSet G)
    (h0 : ∀ᵐ ω ∂μ, ω ∈ G) (hi : InjOn (fun ω => (t ω, r ω)) G) :
    ∃ (Γ : S × U → Ω) (H : Set (S × U)), Measurable Γ ∧ MeasurableSet H ∧ (∀ x ∈ H, Γ x ∈ G ∧ t (Γ x) = x.1 ∧ r (Γ x) = x.2) ∧
      (∀ᵐ R ∂ρ, ∀ᵐ T ∂α, (T, R) ∈ H) ∧
      ∀ A : Ω → Prop, MeasurableSet {ω | A ω} → ((∀ᵐ ω ∂μ, A ω) ↔ ∀ᵐ R ∂ρ, ∀ᵐ T ∂α, (T, R) ∈ H → A (Γ (T, R))) := by
  have hΦ : Measurable fun ω => (t ω, r ω) := ht.prodMk hr
  have : StandardBorelSpace G := hG.standardBorel
  have hf : MeasurableEmbedding fun ω : G => (t ω, r ω) :=
    (hΦ.comp measurable_subtype_coe).measurableEmbedding fun a b h => Subtype.ext (hi a.2 b.2 h)
  obtain ⟨Γ, hΓ, e⟩ := hf.exists_measurable_extend (g := (Subtype.val : G → Ω)) measurable_subtype_coe fun _ => inferInstance
  have e' : ∀ ω ∈ G, Γ (t ω, r ω) = ω := fun ω hω => congrFun e ⟨ω, hω⟩
  have hH : MeasurableSet ((fun ω => (t ω, r ω)) '' G) := hG.image_of_measurable_injOn hΦ hi
  have hsw : ∀ {q : S × U → Prop}, MeasurableSet {x | q x} → ((∀ᵐ x ∂α.prod ρ, q x) ↔ ∀ᵐ R ∂ρ, ∀ᵐ T ∂α, q (T, R)) := by
    intro q hq
    rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hq]
    exact Measure.ae_prod_iff_ae_ae (p := fun x : U × S => q x.swap) (measurable_swap hq)
  refine ⟨Γ, _, hΓ, hH, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨ω, hω, rfl⟩
    simp only
    rw [e' ω hω]
    exact ⟨hω, rfl, rfl⟩
  · refine (hsw hH).1 ?_
    rw [← hl]
    exact (ae_map_iff hΦ.aemeasurable hH).2 (h0.mono fun ω h => ⟨ω, h, rfl⟩)
  · have hs : MeasurableSet {x : S × U | x ∈ (fun ω => (t ω, r ω)) '' G → A (Γ x)} := by
      have : {x : S × U | x ∈ (fun ω => (t ω, r ω)) '' G → A (Γ x)} = ((fun ω => (t ω, r ω)) '' G)ᶜ ∪ Γ ⁻¹' {ω | A ω} := by
        ext x; exact imp_iff_not_or
      rw [this]; exact hH.compl.union (hΓ hA)
    rw [← hsw hs, ← hl, ae_map_iff hΦ.aemeasurable hs]
    refine eventually_congr (h0.mono fun ω h => ?_)
    rw [e' ω h]
    exact ⟨fun h _ => h, fun h' => h' ⟨ω, h, rfl⟩⟩

end IGBlueprint.Lib.N77_5FinPrd.Slw
