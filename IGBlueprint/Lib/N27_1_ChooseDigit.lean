import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import IGBlueprint.Lib.N27_1_HullChildren

/-! 27.1: a measurable choice of the next digit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint PiNat

theorem ChooseDigit {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X} {u : X → ℕ → ℕ} (hu : Measurable u) (hr : (range u).Countable) (n : ℕ) :
    ∃ j : X → ℕ, Measurable j ∧
      ∀ᵐ x ∂μ, x ∈ prefixHull μ f (u x) n →
        x ∈ prefixHull μ f (Function.update (u x) n (j x)) (n+1) := by

  have : Countable (range u) := hr.to_subtype
  let B : ℕ → Set X := fun i => {x | x ∈ prefixHull μ f (Function.update (u x) n i) (n+1)}
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    have e : B i = ⋃ w : range u, u ⁻¹' {(w : ℕ → ℕ)} ∩
        prefixHull μ f (Function.update (w : ℕ → ℕ) n i) (n+1) := by
      ext x
      simp only [B, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · intro hx
        exact ⟨⟨u x, mem_range_self x⟩, rfl, hx⟩
      · rintro ⟨w, hw, hx⟩
        rwa [← hw] at hx
    rw [e]
    exact MeasurableSet.iUnion fun w =>
      (hu (measurableSet_singleton _)).inter (HullChildren (μ := μ) (f := f) _ _).1
  have hex : ∀ x, ∃ i, x ∈ B i ∨ x ∉ ⋃ k, B k := fun x => by
    by_cases h : x ∈ ⋃ k, B k
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun x => Nat.find (hex x),
    measurable_find hex (fun i => (hB i).union (MeasurableSet.iUnion hB).compl), ?_⟩
  have h := ae_all_iff.2 (fun w : range u =>
    (HullChildren (μ := μ) (f := f) (w : ℕ → ℕ) n).2)
  filter_upwards [h] with x hx hp
  obtain ⟨j, hj⟩ := hx ⟨u x, mem_range_self x⟩ hp
  rcases Nat.find_spec (hex x) with h1 | h1
  · exact h1
  · exact absurd (mem_iUnion.2 ⟨j, hj⟩) h1

end IGBlueprint.Lib.N27_1
