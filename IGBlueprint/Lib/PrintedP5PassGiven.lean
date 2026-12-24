import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N27_1FinUni

/-!
# Conditional laws pass from the space of the field to every sample space

If a field `h` on a sample space has law `Q`, then a conditional law of `J` given `H` under `Q`
is also a conditional law of `J ∘ h` given `H ∘ h` under the sample measure. The field is only
almost everywhere measurable, so we first replace it by a measurable version with the same law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

namespace PassGiven

/-- A conditional law is unchanged when the conditioned observation is changed on a null set. -/
theorem given_congr_right {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G G' : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    (hG : G =ᵐ[P] G') : Given P F G' K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2.congr hG, h3, h4, fun A B hA hB => ?_⟩
  have e1 : P {ω | F ω ∈ A ∧ G' ω ∈ B} = P {ω | F ω ∈ A ∧ G ω ∈ B} := measure_congr (by
    filter_upwards [hG] with x hx
    show (F x ∈ A ∧ G' x ∈ B) = (F x ∈ A ∧ G x ∈ B)
    rw [hx])
  rw [e1, h5 A B hA hB]

end PassGiven

/-- **A1, second part.** A conditional law on the space of the field holds on every sample space. -/
theorem given_on_field {U : Window} {Q : Measure (Fld U)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld U} (hh : HasLawOn P h Q) {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] {H : Fld U → X} {J : Fld U → Y} {ν : X → Measure Y} (hG : Given Q H J ν) :
    Given P (fun x => H (h x)) (fun x => J (h x)) ν := by
  obtain ⟨hm, hlaw⟩ := hh
  -- A measurable version of the field has the same law.
  have hlaw' : P.map (hm.mk h) = Q := by
    rw [← hlaw]
    exact (Measure.map_congr hm.ae_eq_mk).symm
  rw [← hlaw'] at hG
  have h1 := Lib.N27_1Fin.given_pull hm.measurable_mk hG
  have hF : (H ∘ hm.mk h) =ᵐ[P] fun x => H (h x) := by
    filter_upwards [hm.ae_eq_mk] with x hx
    simp [hx]
  have hJ : (J ∘ hm.mk h) =ᵐ[P] fun x => J (h x) := by
    filter_upwards [hm.ae_eq_mk] with x hx
    simp [hx]
  exact PassGiven.given_congr_right (Lib.N27_1Fin.given_congr h1 hF) hJ

end IGBlueprint.PrintedP5

