import IGBlueprint.Lib.N26_3_Types
import IGBlueprint.Capacity

/-! 26.3: a compact set is cut into disjoint measurable cells near finitely many dense points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem dense_cells {U : Window} {z : ℕ → ℂ} (hd : denseList U z)
    {K : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty) (hku : K ⊆ points U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset ℕ) (E : ℕ → Set ℂ), s.Nonempty ∧
      (∀ i ∈ s, MeasurableSet (E i) ∧ E i ⊆ Metric.ball (z i) δ ∧
        (K ∩ Metric.ball (z i) δ).Nonempty) ∧
      (s : Set ℕ).PairwiseDisjoint E ∧ (⋃ i ∈ s, E i) = K := by
  have hcov : ∀ x ∈ K, ∃ i, x ∈ Metric.ball (z i) δ := by
    intro x hx
    obtain ⟨b, ⟨i, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 (hd.2 (hku hx)) δ hδ
    exact ⟨i, hb⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun i => Metric.ball (z i) δ)
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 (hcov x hx))
  set s := t.filter (fun i => (K ∩ Metric.ball (z i) δ).Nonempty) with hs
  have hcov' : ∀ x ∈ K, ∃ i ∈ s, x ∈ Metric.ball (z i) δ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨i, Finset.mem_filter.2 ⟨hi, x, hx, hxi⟩, hxi⟩
  let E : ℕ → Set ℂ := fun i => (K ∩ Metric.ball (z i) δ) \
    ⋃ j ∈ s.filter (fun j => j < i), Metric.ball (z j) δ
  refine ⟨s, E, ?_, fun i hi => ⟨?_, ?_, (Finset.mem_filter.1 hi).2⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, -⟩ := hcov' x hx
    exact ⟨i, hi⟩
  · exact (hc.measurableSet.inter measurableSet_ball).diff
      (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_ball)
  · exact fun x hx => hx.1.2
  · intro i hi j hj hij
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hxj.2 (mem_biUnion (Finset.mem_filter.2 ⟨hi, h⟩) hxi.1.2)
    · exact hxi.2 (mem_biUnion (Finset.mem_filter.2 ⟨hj, h⟩) hxj.1.2)
  · ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, -, hxi⟩ := mem_iUnion₂.1 hx
      exact hxi.1.1
    · have hne' : (s.filter (fun i => x ∈ Metric.ball (z i) δ)).Nonempty := by
        obtain ⟨i, hi, hxi⟩ := hcov' x hx
        exact ⟨i, Finset.mem_filter.2 ⟨hi, hxi⟩⟩
      set m := (s.filter (fun i => x ∈ Metric.ball (z i) δ)).min' hne' with hm
      have hmm := Finset.mem_filter.1 (Finset.min'_mem _ hne')
      refine mem_iUnion₂.2 ⟨m, hmm.1, ⟨hx, hmm.2⟩, fun h => ?_⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      obtain ⟨hjs, hjm⟩ := Finset.mem_filter.1 hj
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨hjs, hxj⟩)) (not_le.2 hjm)

end IGBlueprint.Lib.N26_3
