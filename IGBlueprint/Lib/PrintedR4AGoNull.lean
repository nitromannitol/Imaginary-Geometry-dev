import IGBlueprint.Lib.PrintedR4AGoTransfer

/-!
# Null sets of the ordinary coupling

A property which holds almost everywhere for the law of the ordinary field and stopped drive holds
for the singular field, shifted back, and its stopped drive, on the event where the transfer applies.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open InteractingSLE LQGMetric

namespace IGBlueprint.PrintedIV.R4A

theorem ae_shifted_of_transfer {Ω Ω' S : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} [MeasurableSpace S] {P : Measure Ω} {μ : Measure Ω'}
    {h : Ω → DistOn upperHalfPlaneOpens} {h' : Ω' → DistOn upperHalfPlaneOpens}
    {S2 : Ω → S} {S1 : Ω' → S} (f : DistOn upperHalfPlaneOpens) (E : S → Prop)
    (hh : Measurable h) (hS : Measurable S2)
    (hT : ∀ A : Set (DistOn upperHalfPlaneOpens × S), MeasurableSet A →
      (∀ᵐ o ∂P, E (S2 o) → (h o + f, S2 o) ∈ A) →
      ∀ᵐ p ∂μ, E (S1 p) → (h' p, S1 p) ∈ A)
    {G : DistOn upperHalfPlaneOpens × S → Prop}
    (hG : ∀ᵐ q ∂P.map (fun o => (h o, S2 o)), G q) :
    ∀ᵐ p ∂μ, E (S1 p) → G (h' p - f, S1 p) := by
  obtain ⟨N, hsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have hsh : Measurable fun q : DistOn upperHalfPlaneOpens × S => (q.1 - f, q.2) := by
    refine Measurable.prodMk (measurable_distOn_iff.2 fun φ => ?_) measurable_snd
    exact ((measurable_distOn_iff.1 measurable_id φ).comp measurable_fst).sub_const (f φ)
  have h0 : ∀ᵐ o ∂P, (h o, S2 o) ∉ N := by
    have h1 : ∀ᵐ q ∂P.map (fun o => (h o, S2 o)), q ∉ N :=
      measure_eq_zero_iff_ae_notMem.1 hN
    exact ae_of_ae_map (hh.prodMk hS).aemeasurable h1
  have h2 := hT ((fun q => (q.1 - f, q.2)) ⁻¹' Nᶜ) (hsh hNm.compl) (by
    filter_upwards [h0] with o ho _
    simpa using ho)
  filter_upwards [h2] with p hp hE
  by_contra hc
  exact hp hE (hsub hc)

end IGBlueprint.PrintedIV.R4A
