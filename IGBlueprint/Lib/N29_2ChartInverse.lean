import IGBlueprint.Fields
import LQGMetric.Field.StandardBorelDist

set_option autoImplicit false
noncomputable section

open MeasureTheory Set TopologicalSpace Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

private theorem measurableSet_mem_compactImage {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hc : ∀ ω, ContinuousOn (f ω) K) (hf : ∀ z ∈ K, Measurable fun ω => f ω z) (y : ℂ) :
    MeasurableSet {ω | y ∈ f ω '' K} := by
  by_cases hne : K.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.1 hne]
  letI : Nonempty K := hne.to_subtype
  obtain ⟨d, hd⟩ := exists_dense_seq K
  have hclosure (ω : Ω) : closure (range fun n => f ω (d n)) = f ω '' K := by
    refine Subset.antisymm (closure_minimal ?_ (hK.image_of_continuousOn (hc ω)).isClosed) ?_
    · rintro _ ⟨n, rfl⟩
      exact ⟨d n, (d n).2, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h := (continuousOn_iff_continuous_restrict.1 (hc ω)).continuousAt
        (x := (⟨z, hz⟩ : K))
      have hh := mem_closure_image h (hd (⟨z, hz⟩ : K))
      rw [← range_comp] at hh
      exact hh
  have he : {ω | y ∈ f ω '' K} =
      ⋂ k : ℕ, ⋃ n : ℕ, {ω | dist y (f ω (d n)) < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, ← hclosure ω, Metric.mem_closure_iff]
    constructor
    · intro hy k
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hy (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨n, hn⟩
    · intro hy ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := hy k
      exact ⟨_, mem_range_self n, hn.trans hk⟩
  rw [he]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    measurableSet_lt (measurable_const.dist (hf (d n) (d n).2)) measurable_const

/-- Membership in the image of the fixed chart domain intersected with a closed set is a Borel
condition on a pointwise measurable family of charts. -/
theorem measurableSet_mem_chartImage_inter_closed {Ω : Type} [MeasurableSpace Ω] {V : Window}
    {f : Ω → ℂ → ℂ} (hc : ∀ ω, ContinuousOn (f ω) (points V))
    (hf : ∀ z ∈ points V, Measurable fun ω => f ω z) {C : Set ℂ} (hC : IsClosed C) (y : ℂ) :
    MeasurableSet {ω | y ∈ f ω '' (points V ∩ C)} := by
  have he : {ω | y ∈ f ω '' (points V ∩ C)} = ⋃ n : ℕ,
      {ω | y ∈ f ω '' ((LQGMetric.exhaustK V n : Set ℂ) ∩ C)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨z, ⟨hz, hCz⟩, rfl⟩
      obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset V (isCompact_singleton (x := z))
        (singleton_subset_iff.2 hz)
      exact ⟨n, z, ⟨hn (mem_singleton z), hCz⟩, rfl⟩
    · rintro ⟨n, z, ⟨hz, hCz⟩, rfl⟩
      exact ⟨z, ⟨LQGMetric.exhaustK_subset V n hz, hCz⟩, rfl⟩
  rw [he]
  refine MeasurableSet.iUnion fun n => measurableSet_mem_compactImage
    ((LQGMetric.exhaustK V n).isCompact.inter_right hC) ?_ ?_ y
  · exact fun ω => (hc ω).mono fun z hz => LQGMetric.exhaustK_subset V n hz.1
  · exact fun z hz => hf z (LQGMetric.exhaustK_subset V n hz.1)

/-- Fixed-point evaluations of the inverse of an injective continuous chart are measurable
in a pointwise measurable chart family. -/
theorem measurable_invFunOn_chart {Ω : Type} [MeasurableSpace Ω] {V : Window}
    {f : Ω → ℂ → ℂ} (hc : ∀ ω, ContinuousOn (f ω) (points V))
    (hi : ∀ ω, InjOn (f ω) (points V))
    (hf : ∀ z ∈ points V, Measurable fun ω => f ω z) (y : ℂ) :
    Measurable fun ω => Function.invFunOn (f ω) (points V) y := by
  refine measurable_of_isClosed fun C hC => ?_
  let d : ℂ := Function.invFunOn (fun z : ℂ => z) ∅ y
  have hm := measurableSet_mem_chartImage_inter_closed hc hf isClosed_univ y
  rw [inter_univ] at hm
  have he : (fun ω => Function.invFunOn (f ω) (points V) y) ⁻¹' C =
      {ω | y ∈ f ω '' (points V ∩ C)} ∪
        ({ω | y ∈ f ω '' points V}ᶜ ∩ {ω : Ω | d ∈ C}) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases hy : y ∈ f ω '' points V
    · rw [or_iff_left (fun h => h.1 hy)]
      constructor
      · intro hh
        exact ⟨_, ⟨Function.invFunOn_mem hy, hh⟩, Function.invFunOn_eq hy⟩
      · rintro ⟨z, ⟨hz, hCz⟩, he⟩
        rw [← he, (hi ω).leftInvOn_invFunOn hz]
        exact hCz
    · have hd : Function.invFunOn (f ω) (points V) y = d := by
        unfold d Function.invFunOn
        simp [show ¬∃ a ∈ points V, f ω a = y from hy]
      rw [hd]
      exact ⟨fun h => Or.inr ⟨hy, h⟩,
        fun h => h.elim (fun hv => (hy (image_mono inter_subset_left hv)).elim) And.right⟩
  rw [he]
  exact (measurableSet_mem_chartImage_inter_closed hc hf hC y).union (hm.compl.inter
    (MeasurableSet.const _))

end IGBlueprint.Lib.N29_2
