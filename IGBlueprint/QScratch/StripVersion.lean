import IGBlueprint.QScratch.CutMeasQ

/-! The map from the strip of a cut, measurably in the cut (for `bad_measurable`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The map from the strip of a marked cut has, for every law of cuts, a version which is measurable in the cut and
the point. -/
theorem logPoint_version (τ : Measure AnnularCut) [SFinite τ] :
    ∃ m : AnnularCut × ℂ → ℂ, Measurable m ∧
      ∀ᵐ I ∂τ, I.marked → ∀ z ∈ I.openStrip, m (I, z) = value (I.logPoint z) := by
  obtain ⟨G, P, D, L, T, -, hP, -, -, -, hG, h⟩ := IGBlueprint.Lib.N78_1CutMeas.cut_measurable
  refine ⟨fun x => value (P x), IGBlueprint.Piece.GACross.measurable_value.comp hP, ae_of_all _ fun I hI z hz => ?_⟩
  exact congrArg value ((h I (hG I hI)).2.2.2.2.2 z hz).1

end IGBlueprint.E3
