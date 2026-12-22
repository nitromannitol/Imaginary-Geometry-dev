import IGBlueprint.Arrivals
import IGBlueprint.Lib.N4_6Component

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem annular_choice {X : Type} [MeasurableSpace X] {U : X → Set ℂ}
    (ho : ∀ x, IsOpen (U x))
    (hu : ∀ K : Set ℂ, IsCompact K → MeasurableSet {x | K ⊆ U x})
    {p : X → ℂ} (hp : Measurable p) (b : ℂ) (z : ℕ → ℂ) :
    ∃ i : X → ℕ → ℕ, Measurable i ∧ ∀ x n,
      let C := connectedComponentIn (U x) b
      let R := fun m : ℕ => dist b (p x) / ((m : ℝ)+1)
      let ok := fun j : ℕ => z (j+1) ∈ C ∧ dist (z (j+1)) (p x) ∈ Ioo (R (n+1)) (R n)
      (∃ j, ok j) → i x n ≠ 0 ∧ z (i x n) ∈ C ∧
        dist (z (i x n)) (p x) ∈ Ioo (R (n+1)) (R n) := by
  let ok : ℕ → ℕ → X → Prop := fun n j x =>
    z (j+1) ∈ connectedComponentIn (U x) b ∧
      dist (z (j+1)) (p x) ∈ Ioo (dist b (p x) / (((n+1 : ℕ) : ℝ)+1)) (dist b (p x) / ((n : ℝ)+1))
  have hok : ∀ n j, MeasurableSet {x | ok n j x} := by
    intro n j
    have hC : MeasurableSet {x | z (j+1) ∈ connectedComponentIn (U x) b} := by
      have h := IGBlueprint.Lib.N4_6Component.measurable_compact_component ho hu b
        (isCompact_singleton (x := z (j+1)))
      simpa only [singleton_subset_iff] using h
    have hd : Measurable fun x => dist (z (j+1)) (p x) := measurable_const.dist hp
    have hR : ∀ c : ℝ, Measurable fun x => dist b (p x) / c := fun c =>
      (measurable_const.dist hp).div_const c
    exact hC.inter ((measurableSet_lt (hR _) hd).inter (measurableSet_lt hd (hR _)))
  let q : ℕ → X → ℕ → Prop := fun n x j => ok n j x ∨ ¬∃ k, ok n k x
  have hq : ∀ n x, ∃ j, q n x j := by
    intro n x
    by_cases h : ∃ k, ok n k x
    · obtain ⟨k,hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr h⟩
  have hqm : ∀ n j, MeasurableSet {x | q n x j} := by
    intro n j
    have he : {x | ¬∃ k, ok n k x} = (⋃ k, {x | ok n k x})ᶜ := by
      ext x
      simp
    have h2 : MeasurableSet {x | ¬∃ k, ok n k x} := by
      rw [he]
      exact (MeasurableSet.iUnion fun k => hok n k).compl
    exact (hok n j).union h2
  refine ⟨fun x n => Nat.find (hq n x) + 1, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun n =>
      (measurable_find (hq n) (hqm n)).add_const 1
  · intro x n C R ok' hex
    have hex' : ∃ j, ok n j x := hex
    have h : ok n (Nat.find (hq n x)) x := (Nat.find_spec (hq n x)).resolve_right (not_not_intro hex')
    exact ⟨Nat.succ_ne_zero _, h.1, h.2⟩

end IGBlueprint.Lib.N27_3

