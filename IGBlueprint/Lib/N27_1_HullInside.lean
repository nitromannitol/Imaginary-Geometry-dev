import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! 27.1: a measurable hull lies a.e. in every measurable superset. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint PiNat

theorem HullInside {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {A B : Set X} (hb : MeasurableSet B) (h : A ⊆ B) :
    ∀ᵐ x ∂μ, x ∈ toMeasurable μ A → x ∈ B := by

  rw [ae_iff]
  have h1 : {x | ¬(x ∈ toMeasurable μ A → x ∈ B)} = toMeasurable μ A ∩ Bᶜ := by
    ext x
    simp [Classical.not_imp]
  rw [h1, Measure.measure_toMeasurable_inter hb.compl (measure_ne_top μ A)]
  have h2 : A ∩ Bᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx.2 (h hx.1)
  rw [h2, measure_empty]

end IGBlueprint.Lib.N27_1
