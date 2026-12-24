import IGBlueprint.QScratch.BlockQ2

/-! The map from the strip of a cut, measurably in the cut (for `bad_measurable`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The map from the strip of a marked cut has, for every law of cuts, a version which is measurable in the cut and
the point. (`I.map` is picked by choice among the maps with the listed properties; its graph is a projection of a
Borel set, so it is universally measurable.) -/
theorem logPoint_version (τ : Measure AnnularCut) [SFinite τ] :
    ∃ m : AnnularCut × ℂ → ℂ, Measurable m ∧
      ∀ᵐ I ∂τ, I.marked → ∀ z ∈ I.openStrip, m (I, z) = value (I.logPoint z) := by
  sorry

end IGBlueprint.E3
