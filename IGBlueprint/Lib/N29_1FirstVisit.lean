import IGBlueprint.Lib.N29_1Contact

set_option autoImplicit false
noncomputable section

open Filter Set Topology Metric

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- For a locally simple traversal starting at zero at negative infinity, a nonzero visit is
fresh exactly when it has had no earlier visit to the same point. This identifies the
historical condition in the common-field rule. -/
theorem fresh_iff_first_visit {a : Passage} {s : ℝ} (hI : a.I = univ)
    (hc : Continuous a.pos) (hzero : Tendsto a.pos atBot (𝓝 0)) (hne : a.pos s ≠ 0)
    (harc : a.localArc s) : a.fresh s ↔ ∀ t < s, a.pos t ≠ a.pos s := by
  constructor
  · intro hf t ht he
    have hN : ball s (s-t) ∈ 𝓝 s := ball_mem_nhds _ (sub_pos.2 ht)
    have hnot : t ∉ ball s (s-t) := by simp [Real.dist_eq, abs_of_neg (sub_neg.2 ht), not_lt, neg_sub]
    exact hf.2.2 _ hN (subset_closure ⟨t, ⟨⟨by rw [hI]; exact mem_univ t, ht.le⟩, hnot⟩, he⟩)
  · intro hfirst
    refine ⟨harc, ⟨by rw [hI]; exact mem_univ s, Set.mem_Iic.2 le_rfl⟩, ?_⟩
    intro N hN
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    let r := ‖a.pos s‖ / 2
    have hr : 0 < r := div_pos (norm_pos_iff.2 hne) two_pos
    obtain ⟨S, hS⟩ := eventually_atBot.1 (hzero.eventually (ball_mem_nhds (0 : ℂ) hr))
    let B := min S (s-δ)
    let K := closedBall (0 : ℂ) r ∪ a.pos '' Icc B (s-δ)
    have hK : IsClosed K := isClosed_closedBall.union (isCompact_Icc.image hc).isClosed
    have hsub : a.pos '' ((a.I ∩ Iic s) \ N) ⊆ K := by
      rintro _ ⟨t, ⟨ht, htN⟩, rfl⟩
      have hts : t ≤ s-δ := by
        by_contra hn
        apply htN
        apply hball
        rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.2)]
        linarith
      by_cases h : t ≤ B
      · exact Or.inl (ball_subset_closedBall (hS t (h.trans (min_le_left _ _))))
      · exact Or.inr ⟨t, ⟨le_of_not_ge h, hts⟩, rfl⟩
    have hnot : a.pos s ∉ K := by
      rintro (h | ⟨t, ht, he⟩)
      · rw [mem_closedBall_zero_iff] at h
        have hn := norm_pos_iff.2 hne
        dsimp [r] at h
        linarith
      · exact hfirst t (ht.2.trans_lt (sub_lt_self _ hδ)) he
    exact fun h => hnot (closure_minimal hsub hK h)

end IGBlueprint.Lib.N29_1
