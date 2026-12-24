import IGBlueprint.Lib.N1_1Cond
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-!
# Reading `Given` for events which are not Borel

`ae_of_given` asks for a measurable event. An event of the form "the line follows the rays at every time" has a
quantifier over a continuum of times, so its complement is in general only analytic. These are the two readings of
the conditional law for such events.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace IGBlueprint.Lib.N79_1GivenNull

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **`Given`, for a null measurable event.** -/
theorem ae_of_given_null [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hG : Given P F G K) {E : Set (X × Y)}
    (hE : NullMeasurableSet E (P.map fun ω => (F ω, G ω)))
    (h : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, (x, y) ∈ E) :
    ∀ᵐ ω ∂P, (F ω, G ω) ∈ E := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hG
  have := hκ
  obtain ⟨E', hsub, hE', hae⟩ := hE.exists_measurable_subset_ae_eq
  have hN : (P.map fun ω => (F ω, G ω)) (E \ E') = 0 := (ae_le_set.1 hae.symm.le)
  obtain ⟨N, hN1, -, hN0⟩ := exists_measurable_superset_of_null hN
  have h1 : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, (x, y) ∉ N := by
    have h2 : ∀ᵐ p ∂(P.map F) ⊗ₘ κ, p ∉ N := by
      rw [← hlaw]
      exact measure_eq_zero_iff_ae_notMem.1 hN0
    exact Measure.ae_ae_of_ae_compProd h2
  have h3 := IGBlueprint.Lib.N1_1.ae_of_given hG hE' (by
    filter_upwards [h, h1, hκK] with x hx hx1 hxK
    rw [hxK] at hx1
    filter_upwards [hx, hx1] with y hy hy1
    by_contra hc
    exact hy1 (hN1 ⟨hy, hc⟩))
  exact h3.mono fun ω hω => hsub hω

/-- **`Given`, for an event whose failure is analytic in a Polish reading of the pair.** -/
theorem ae_of_given_analytic [Nonempty Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hG : Given P F G K) {c : X × Y → Z} (hc : Measurable c) {A : Set Z}
    (hA : AnalyticSet A) (h : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, c (x, y) ∉ A) :
    ∀ᵐ ω ∂P, c (F ω, G ω) ∉ A := by
  refine ae_of_given_null hG (E := (c ⁻¹' A)ᶜ) ?_ h
  have hA' := InteractingSLE.analyticSet_nullMeasurableSet hA
    ((P.map fun ω => (F ω, G ω)).map c)
  exact (hA'.preimage (hc.measurePreserving _).quasiMeasurePreserving).compl

end IGBlueprint.Lib.N79_1GivenNull
