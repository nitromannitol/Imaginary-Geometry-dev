import IGBlueprint.Lib.PrintedP16Root
import IGBlueprint.Lib.PrintedP16PlaneInfinity

/-! # Theorem 1.6 in the whole plane from the uniqueness of the curve alone -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- The mean at a time which may be infinite, from the library form of the statement. -/
theorem namedMean_end (p : Seed) (hp : p.good) : NamedMean p := by
  intro J hJ hJf τ hτ
  obtain ⟨M, hM, hG⟩ := plane_markov_curve_end_mean p hp J hJ hJf hτ.1 hτ.2.1 hτ.2.2
  refine ⟨M, Filter.Eventually.mono hM fun x h => ⟨fun ht => ⟨h.1 ht, ?_⟩, h.2.2⟩, hG⟩
  have h2 := h.2.1
  rw [ht] at h2
  exact h2

/-- **Theorem 1.6 in the whole plane**, with the uniqueness of the curve as the one premise. -/
theorem counter_END_of_unique (hUnique : CurveUnique) :
    type_of% (counter_END_of namedMean_end hUnique) :=
  counter_END_of namedMean_end hUnique

end IGBlueprint.PrintedIV
