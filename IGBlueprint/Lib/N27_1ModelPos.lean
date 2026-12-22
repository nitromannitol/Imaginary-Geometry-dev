import IGBlueprint.Lib.N27_1CommonGraph

/-! Node 27.1 (board draft, igc-c2): **Part B (b), from curve positivity to field positivity.**

The cap section bound (CapTV) needs a field event of positive probability under the unit-scale
model field law. Part A produces positivity of *curve* events. A graph `G` that decodes the curve
from the field almost surely transfers one to the other: the field event `G ⁻¹' B` has the same
mass as the curve event `B` (`map_snd_preimage_eq`). `pos_field_of_pos_curve` gives the positive
form, and `pos_field_of_atOpening` applies it to an opening graph (`atOpening`) under the paired
law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ModelPos

theorem map_snd_preimage_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} {G : β → α} (hG : Measurable G) (hdec : ∀ᵐ x ∂μ, G x.2 = x.1)
    {B : Set α} (hB : MeasurableSet B) :
    (μ.map Prod.snd) (G ⁻¹' B) = (μ.map Prod.fst) B := by
  rw [Measure.map_apply measurable_snd (hG hB), Measure.map_apply measurable_fst hB]
  apply measure_congr
  filter_upwards [hdec] with x hx
  show (G x.2 ∈ B) = (x.1 ∈ B)
  rw [hx]

theorem pos_field_of_pos_curve {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} {G : β → α} (hG : Measurable G) (hdec : ∀ᵐ x ∂μ, G x.2 = x.1)
    {B : Set α} (hB : MeasurableSet B) (hpos : 0 < (μ.map Prod.fst) B) :
    0 < (μ.map Prod.snd) (G ⁻¹' B) := by
  rw [map_snd_preimage_eq hG hdec hB]
  exact hpos

/-- **Opening graphs transfer curve positivity to the field.** If the segment through the inner
edge lies in `B` with positive probability under the paired law, then so does the decoded middle
field. -/
theorem pos_field_of_atOpening {N : Nest} {k : ℝ} {w : Word} {G : Fld N.middle.inside → Curve}
    (hG : atOpening N k w G) {B : Set Curve} (hB : MeasurableSet B)
    (hpos : 0 < (paired k w) {x | x.1.through N.inner.edge.trace ∈ B}) :
    0 < (paired k w) {x | G (restrictField N.middle.inside x.2) ∈ B} := by
  have hset : {x : Curve × HField | G (restrictField N.middle.inside x.2) ∈ B} =ᵐ[paired k w]
      {x | x.1.through N.inner.edge.trace ∈ B} := by
    filter_upwards [hG.2] with x hx
    show (G (restrictField N.middle.inside x.2) ∈ B) = (x.1.through N.inner.edge.trace ∈ B)
    rw [hx]
  rw [measure_congr hset]
  exact hpos

end ModelPos

end IGBlueprint.Lib.N27_1
