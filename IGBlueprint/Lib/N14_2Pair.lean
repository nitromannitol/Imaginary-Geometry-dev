import IGBlueprint.Lib.N14_2Conditional
import IGBlueprint.Lib.N14_2Ends

/-! The uniqueness assumption first gives dilation invariance. Only
after excluding returns to zero can we apply uniqueness to the pair
with traversal reversed and the two ends interchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem pair_invariant {R S : Curve → Measure Curve → Prop}
    {A : Measure (Curve × Curve) → Prop}
    (hA : ∀ P, A P ↔ IsProbabilityMeasure P ∧
      (∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
        c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧
      Conditional P Prod.snd Prod.fst R ∧ Conditional P Prod.fst Prod.snd S)
    (hr : ∀ a, ∀ ha : 0 < a, ∀ c ν, R c ν → R (dilate ha c) (ν.map (dilate ha)))
    (hs : ∀ a, ∀ ha : 0 < a, ∀ c ν, S c ν → S (dilate ha c) (ν.map (dilate ha)))
    (ir : ∀ c : Curve, (c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) →
      ∀ ν, R c ν → R (reverseInversion c) (ν.map reverseInversion))
    (is' : ∀ c : Curve, (c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) →
      ∀ ν, S c ν → S (reverseInversion c) (ν.map reverseInversion))
    {P : Measure (Curve × Curve)} (hp : A P) (hu : ∀ Q, A Q → Q = P) :
    P.map (Prod.map reverseInversion reverseInversion) = P := by
  let E := fun c : Curve => c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace
  have h := (hA P).mp hp
  have : IsProbabilityMeasure P := h.1
  have hd (a : ℝ) (ha : 0 < a) : P.map (Prod.map (dilate ha) (dilate ha)) = P := by
    apply hu
    apply (hA _).mpr
    exact map_both (A := E) (dilate ha) h
      (h.2.1.mono fun _ hz c hc => dilated_endpoints ha (hz c hc))
      (Eventually.of_forall (hr a ha)) (Eventually.of_forall (hs a ha))
  obtain ⟨h₁,h₂⟩ := both_ends h.2.1
  apply hu
  apply (hA _).mpr
  exact map_both (A := E) reverseInversion h (transformed_ends h.2.1 hd)
    (h₂.mono ir) (h₁.mono is')

end IGBlueprint.Lib.N14_2
