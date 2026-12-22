import IGBlueprint.Lib.N22_1FiberUniqueRead

/-!
# Node 27.4: a selector constant on the fibers of the stopped observation has a stopped reader
(card 70)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N27_4

open IGBlueprint

/-- A measurable selector which is constant on the fibers of an `m`-measurable observation
inside `E` agrees on `E`, almost surely, with an `m`-measurable function. -/
theorem exists_stop_reader {Ω Y : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace Y] [MeasurableEq Y]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {D : Ω → Y} (hD : Measurable[m] D) {sel : Ω → ℝ} (hsel : Measurable sel)
    {E : Set Ω} (hE : MeasurableSet E)
    (hfib : ∀ ω ∈ E, ∀ ω' ∈ E, D ω = D ω' → sel ω = sel ω') :
    ∃ x_post : Ω → ℝ, Measurable[m] x_post ∧ ∀ᵐ ω ∂P, ω ∈ E → x_post ω = sel ω := by
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hrec : Recovers (P.restrict E) D sel :=
    N22_1.recovers_of_conull_fiber_unique (P := P.restrict E) (A := D) (X := sel)
      (hD.mono hm le_rfl) hsel (ae_restrict_mem hE) hfib
  obtain ⟨-, f, hf, hae⟩ := hrec
  exact ⟨f ∘ D, hf.comp hD, (ae_restrict_iff' hE).1 hae⟩

/-- The same reader when the selector depends on the sample only through data `T` which the
observation determines. No measurable structure on `T` is used. -/
theorem exists_stop_reader_of_data {Ω Y Z : Type} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [MeasurableEq Y]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {D : Ω → Y} (hD : Measurable[m] D) {sel : Ω → ℝ} (hsel : Measurable sel)
    {E : Set Ω} (hE : MeasurableSet E) {T : Ω → Z}
    (hDT : ∀ ω ∈ E, ∀ ω' ∈ E, D ω = D ω' → T ω = T ω')
    (hTsel : ∀ ω ∈ E, ∀ ω' ∈ E, T ω = T ω' → sel ω = sel ω') :
    ∃ x_post : Ω → ℝ, Measurable[m] x_post ∧ ∀ᵐ ω ∂P, ω ∈ E → x_post ω = sel ω :=
  exists_stop_reader hm hD hsel hE fun ω hω ω' hω' h =>
    hTsel ω hω ω' hω' (hDT ω hω ω' hω' h)

end IGBlueprint.Lib.N27_4
