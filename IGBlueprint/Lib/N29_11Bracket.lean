import IGBlueprint.Lib.N29_11Switch
import IGBlueprint.Lib.N29_1W

/-!
# Node 29.11: the lifted path lies in one strip
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1

variable {G : ℤ → ℝ → ℂ} {q : ℝ → ℂ}

theorem bracket (hg : Tower G) (hq : Continuous q)
    (hr : ∀ i, Persists (G i) q ∧ ∀ t, ¬ Swap (G i) q t) :
    ∃ j, InStrip G q j := by
  obtain ⟨hG, htr⟩ := hg
  refine exists_between hG (c := fullTurn) Real.two_pi_pos htr (range_nonempty q) fun i => ?_
  have hf := hG i
  obtain ⟨-, -, -, hcov, -⟩ := hf.sides
  by_contra h
  rw [not_or] at h
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Set.not_subset.1 h.1
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Set.not_subset.1 h.2
  have huD : q u ∈ downSet (G i) := by
    have h1 : q u ∈ (range (G i))ᶜ := fun h => hu (hf.subset_closure_sides h).1
    rw [← hcov] at h1
    exact h1.resolve_left fun h => hu (subset_closure h)
  have hvU : q v ∈ upSet (G i) := by
    have h1 : q v ∈ (range (G i))ᶜ := fun h => hv (hf.subset_closure_sides h).2
    rw [← hcov] at h1
    exact h1.resolve_right fun h => hv (subset_closure h)
  rcases lt_trichotomy u v with huv | huv | huv
  · obtain ⟨t, ht⟩ := exists_switch_of_persists hf hq (hr i).1 (Or.inr ⟨rfl, rfl⟩) huv huD hvU
    exact (hr i).2 t (Or.inr ht)
  · subst huv
    exact hu (subset_closure hvU)
  · obtain ⟨t, ht⟩ := exists_switch_of_persists hf hq (hr i).1 (Or.inl ⟨rfl, rfl⟩) huv hvU huD
    exact (hr i).2 t (Or.inl ht)

end IGBlueprint.Lib.N29_11
