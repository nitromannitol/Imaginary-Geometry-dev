import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import IGBlueprint.Lib.N27_1_ChooseDigit

/-! 27.1: measurable prefixes built digit by digit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint PiNat

theorem BuildPrefixes {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X} :
    ∃ u : ℕ → X → ℕ → ℕ, (∀ n, Measurable (u n)) ∧
      (∀ n x i, i < n → u (n+1) x i = u n x i) ∧
      ∀ᵐ x ∂μ, x ∈ range f → ∀ n, x ∈ prefixHull μ f (u n x) n := by

  let V := {v : X → ℕ → ℕ // Measurable v ∧ (range v).Countable}
  have step : ∀ (n : ℕ) (v : V), ∃ v' : V, (∀ x i, i ≠ n → v'.1 x i = v.1 x i) ∧
      ∀ᵐ x ∂μ, x ∈ prefixHull μ f (v.1 x) n → x ∈ prefixHull μ f (v'.1 x) (n+1) := by
    intro n v
    obtain ⟨j, hj, hae⟩ := ChooseDigit (μ := μ) (f := f) v.2.1 v.2.2 n
    refine ⟨⟨fun x => Function.update (v.1 x) n (j x), ?_, ?_⟩,
      fun x i hi => Function.update_of_ne hi _ _, hae⟩
    · refine measurable_pi_iff.2 fun i => ?_
      by_cases h : i = n
      · subst h
        simpa only [Function.update_self] using hj
      · have e : (fun x => Function.update (v.1 x) n (j x) i) = fun x => v.1 x i :=
          funext fun x => Function.update_of_ne h _ _
        rw [e]
        exact measurable_pi_iff.1 v.2.1 i
    · refine (v.2.2.image2 countable_univ (fun w k => Function.update w n k)).mono ?_
      rintro _ ⟨x, rfl⟩
      exact mem_image2_of_mem (mem_range_self x) (mem_univ _)
  choose next hkeep hae using step
  let v0 : V := ⟨fun _ _ => 0, measurable_const, (countable_singleton _).mono range_const_subset⟩
  let u : ℕ → V := fun n => Nat.rec v0 (fun k v => next k v) n
  refine ⟨fun n => (u n).1, fun n => (u n).2.1,
    fun n x i hi => hkeep n (u n) x i (ne_of_lt hi), ?_⟩
  filter_upwards [ae_all_iff.2 (fun n => hae n (u n))] with x hx hf n
  induction n with
  | zero =>
    rw [prefixHull, cylinder_zero, image_univ]
    exact ⟨subset_toMeasurable _ _ hf, subset_closure hf⟩
  | succ k ih => exact hx k ih

end IGBlueprint.Lib.N27_1
