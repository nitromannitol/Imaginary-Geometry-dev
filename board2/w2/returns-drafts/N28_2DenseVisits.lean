import IGBlueprint.Lib.N28_2RationalArcs
import Mathlib.Topology.Baire.Lemmas

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2

/-- The multiple-visit set on a compact time interval is nowhere dense
when every visit is locally simple and the path has no retraced interval.
The countable tests are pairs of separated rational time intervals. -/
theorem dense_single_visits {f : ℝ → ℂ} {L T : ℝ} (hf : Continuous f)
    (hl : ∀ s ∈ Icc L T, ∃ N ∈ 𝓝 s, InjOn f (N ∩ Icc L T))
    (hnew : ∀ r t s, r < t → s < r → t ≤ T → ¬ f '' Icc r t ⊆ f '' Iic s) :
    IsOpen {s | ¬ (s ∈ Icc L T ∧ ∃ t ∈ Icc L T, s ≠ t ∧ f s = f t)} ∧
    Dense {s | ¬ (s ∈ Icc L T ∧ ∃ t ∈ Icc L T, s ≠ t ∧ f s = f t)} := by
  classical
  let K := Icc L T
  let I := ℚ × ℚ × ℚ × ℚ
  let A (i : I) := Icc (max L (i.1 : ℝ)) (min T (i.2.1 : ℝ))
  let B (i : I) := Icc (max L (i.2.2.1 : ℝ)) (min T (i.2.2.2 : ℝ))
  let good (i : I) := InjOn f (A i) ∧ InjOn f (B i) ∧
    ((i.2.1 : ℝ) < i.2.2.1 ∨ (i.2.2.2 : ℝ) < i.1)
  let F (i : I) : Set ℝ := if good i then A i ∩ f ⁻¹' (f '' B i) else ∅
  have hFclosed (i : I) : IsClosed (F i) := by
    dsimp only [F]
    split
    · exact isClosed_Icc.inter ((isCompact_Icc.image hf).isClosed.preimage hf)
    · exact isClosed_empty
  have hFempty (i : I) : interior (F i) = ∅ := by
    dsimp only [F]
    split
    next hg =>
      by_cases hA : max L (i.1 : ℝ) ≤ min T (i.2.1 : ℝ)
      · by_cases hB : max L (i.2.2.1 : ℝ) ≤ min T (i.2.2.2 : ℝ)
        · exact overlap_times_empty_interior hf hA hB hg.1 hg.2.1
            (hg.2.2.imp (fun h => (min_le_right _ _).trans_lt (h.trans_le (le_max_right _ _)))
              (fun h => (min_le_right _ _).trans_lt (h.trans_le (le_max_right _ _))))
            (min_le_left _ _) (min_le_left _ _) hnew
        · simp [B,Icc_eq_empty_of_lt (lt_of_not_ge hB)]
      · simp [A,Icc_eq_empty_of_lt (lt_of_not_ge hA)]
    · simp
  have hDense : Dense (⋂ i : I, (F i)ᶜ) := dense_iInter_of_isOpen
    (fun i => (hFclosed i).isOpen_compl) (fun i => interior_eq_empty_iff_dense_compl.1 (hFempty i))
  have hcover : {s | s ∈ K ∧ ∃ t ∈ K, s ≠ t ∧ f s = f t} ⊆ ⋃ i : I, F i := by
    rintro s ⟨hs,t,ht,hst,he⟩
    obtain ⟨N,hN,hNi⟩ := hl s hs
    obtain ⟨M,hM,hMi⟩ := hl t ht
    have hchoose : ∃ i : I, s ∈ A i ∧ t ∈ B i ∧ good i := by
      rcases lt_or_gt_of_ne hst with h | h
      · obtain ⟨a,b,c,d,hab,hcd,hsep,hsubN,hsubM⟩ := separated_rational_intervals h hN hM
        refine ⟨(a,b,c,d),⟨max_le hs.1 hab.1,le_min hs.2 hab.2⟩,
          ⟨max_le ht.1 hcd.1,le_min ht.2 hcd.2⟩,?_,?_,Or.inl hsep⟩
        · exact hNi.mono fun x hx => ⟨hsubN ⟨(le_max_right _ _).trans hx.1,hx.2.trans (min_le_right _ _)⟩,
            (le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩
        · exact hMi.mono fun x hx => ⟨hsubM ⟨(le_max_right _ _).trans hx.1,hx.2.trans (min_le_right _ _)⟩,
            (le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩
      · obtain ⟨a,b,c,d,hab,hcd,hsep,hsubM,hsubN⟩ := separated_rational_intervals h hM hN
        refine ⟨(c,d,a,b),⟨max_le hs.1 hcd.1,le_min hs.2 hcd.2⟩,
          ⟨max_le ht.1 hab.1,le_min ht.2 hab.2⟩,?_,?_,Or.inr hsep⟩
        · exact hNi.mono fun x hx => ⟨hsubN ⟨(le_max_right _ _).trans hx.1,hx.2.trans (min_le_right _ _)⟩,
            (le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩
        · exact hMi.mono fun x hx => ⟨hsubM ⟨(le_max_right _ _).trans hx.1,hx.2.trans (min_le_right _ _)⟩,
            (le_max_left _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩
    obtain ⟨i,hsa,htb,hg⟩ := hchoose
    apply mem_iUnion.2
    refine ⟨i,?_⟩
    simp only [F,if_pos hg]
    exact ⟨hsa,t,htb,he.symm⟩
  refine ⟨(closed_repeat_times isCompact_Icc hf hl).isOpen_compl,hDense.mono ?_⟩
  intro s hs hn
  obtain ⟨i,hi⟩ := mem_iUnion.1 (hcover hn)
  exact (mem_iInter.1 hs i) hi

end IGBlueprint.Lib.N28_2
