import IGBlueprint.CommonGate
import IGBlueprint.Capacity

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem seed_blocks {U : Window} {C : Set ℂ} (hc : C.Countable)
    (h : C ⊆ points U) (hd : points U ⊆ closure C) (hu : (points U).Nonempty) :
    ∃ z : ℕ → ℂ, denseList U z ∧
      ∀ w ∈ C, ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ n, z (f n) = w := by
  have hne : C.Nonempty := by
    rcases C.eq_empty_or_nonempty with h0 | h0
    · rw [h0, closure_empty] at hd
      exact absurd (subset_empty_iff.1 hd) hu.ne_empty
    · exact h0
  obtain ⟨z0, hz0⟩ := hc.exists_eq_range hne
  have hr : range (fun n => z0 (Nat.unpair n).1) = C := by
    rw [hz0]
    refine Subset.antisymm (by rintro _ ⟨n, rfl⟩; exact mem_range_self _) ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Nat.pair i 0, by simp [Nat.unpair_pair]⟩
  refine ⟨fun n => z0 (Nat.unpair n).1, ⟨hr.le.trans h, by rw [hr]; exact hd⟩, fun w hw => ?_⟩
  rw [hz0] at hw
  obtain ⟨i, rfl⟩ := hw
  refine ⟨fun n => Nat.pair i n, fun m n hmn => ?_, fun n => by simp [Nat.unpair_pair]⟩
  have := congrArg (fun p => (Nat.unpair p).2) hmn
  simpa [Nat.unpair_pair] using this
