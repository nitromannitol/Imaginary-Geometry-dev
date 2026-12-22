import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import IGBlueprint.Lib.N27_1_HullInside

/-! 27.1: a point of a prefix hull lies a.e. in a child hull. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint PiNat

def prefixHull {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : (ℕ → ℕ) → X) (w : ℕ → ℕ) (n : ℕ) : Set X :=
  toMeasurable μ (f '' cylinder w n) ∩ closure (f '' cylinder w n)

theorem HullChildren {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X} (w : ℕ → ℕ) (n : ℕ) :
    MeasurableSet (prefixHull μ f w n) ∧
    ∀ᵐ x ∂μ, x ∈ prefixHull μ f w n →
      ∃ j, x ∈ prefixHull μ f (Function.update w n j) (n+1) := by

  have hm : ∀ w' n', MeasurableSet (prefixHull μ f w' n') := fun w' n' =>
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  refine ⟨hm w n, ?_⟩
  have hsub : f '' cylinder w n ⊆ ⋃ j, prefixHull μ f (Function.update w n j) (n+1) := by
    rw [← iUnion_cylinder_update w n, image_iUnion]
    exact iUnion_mono fun j => subset_inter (subset_toMeasurable _ _) subset_closure
  filter_upwards [HullInside (μ := μ)
    (MeasurableSet.iUnion fun j => hm (Function.update w n j) (n+1)) hsub] with x hx h
  exact mem_iUnion.1 (hx h.1)

end IGBlueprint.Lib.N27_1
