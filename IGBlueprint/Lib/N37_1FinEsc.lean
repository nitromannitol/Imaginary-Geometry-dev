import IGBlueprint.Lib.N37_1FinDefs

/-!
# Node 37.1, steps `ReturnStep` and `EscapeStep`: topology of one path

* `returnStep`: infinitely many returns to the small disc give an infinite sequence of disjoint passages from the small disc to
  the boundary of the large disc.
* `escapeStep`: escape from a neighborhood of each point except the source gives escape from every compact set. Near the source, the
  path misses a small circle after some level, and its exits are outside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N37_1Fin

/-- **Step `ReturnStep`.** -/
theorem returnStep : ReturnStep := by
  intro y T o r hr hT hy hex hret
  have key : ∀ i, ∃ a b : ℝ, ∃ n, T i < a ∧ a < b ∧ b ≤ T n ∧ y '' Icc a b ⊆ closedBall o (2 * r) ∧
      r ≤ dist (y a) (y b) := fun i => by
    obtain ⟨t, ⟨n₀, hn₀⟩, hit, hyt⟩ := hret i
    obtain ⟨n, hn, hnn⟩ := (hex.and (eventually_ge_atTop n₀)).exists
    have htn : t ≤ T n := hn₀.trans (hT hnn)
    have hc : ContinuousOn (fun s => dist (y s) o) (Icc t (T n)) :=
      continuous_dist.comp_continuousOn ((hy.mono fun s hs => ⟨n, hs.2⟩).prodMk continuousOn_const)
    have h2 : (2 * r) ∈ (fun s => dist (y s) o) '' Icc t (T n) := by
      refine intermediate_value_Icc htn hc ⟨?_, ?_⟩
      · exact (by linarith [mem_ball.1 hyt] : dist (y t) o ≤ 2 * r)
      · exact (not_le.1 fun h => hn (mem_closedBall.2 h)).le
    let D : Set ℝ := Icc t (T n) ∩ (fun s => dist (y s) o) ⁻¹' {2 * r}
    have hD : IsCompact D := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hDne : D.Nonempty := by obtain ⟨s, hs, h⟩ := h2; exact ⟨s, hs, h⟩
    obtain ⟨b, hb, hbm⟩ := hD.exists_isLeast hDne
    have hb2 : dist (y b) o = 2 * r := hb.2
    have htb : t < b := by
      refine lt_of_le_of_ne hb.1.1 fun h => ?_
      rw [← h] at hb2; linarith [mem_ball.1 hyt]
    refine ⟨t, b, n, hit, htb, hb.1.2, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [mem_closedBall]
      by_contra h
      obtain ⟨s', hs', h'⟩ := intermediate_value_Icc hs.1 (hc.mono (Icc_subset_Icc_right (hs.2.trans hb.1.2)))
        (show 2 * r ∈ Icc (dist (y t) o) (dist (y s) o) from ⟨by linarith [mem_ball.1 hyt], (not_le.1 h).le⟩)
      have h1 := hbm ⟨⟨hs'.1, hs'.2.trans (hs.2.trans hb.1.2)⟩, h'⟩
      have h3 : s = b := le_antisymm hs.2 (h1.trans hs'.2)
      rw [h3] at h; exact h hb2.le
    · have h1 := dist_triangle (y b) (y t) o
      rw [dist_comm (y b) (y t)] at h1
      linarith [mem_ball.1 hyt]
  choose a b n h1 h2 h3 h4 h5 using key
  let m : ℕ → ℕ := fun i => Nat.rec 0 (fun _ j => n j) i
  exact ⟨fun i => a (m i), fun i => b (m i), fun i =>
    ⟨h2 _, (h3 (m i)).trans_lt (h1 (m (i + 1))), ⟨_, h3 _⟩, h4 _, h5 _⟩⟩

/-- **Step `EscapeStep`.** -/
theorem escapeStep : EscapeStep := by
  intro y T A hA h0 hT hy hex hloc K hK hKc
  -- compact sets without the source
  have key : ∀ C ⊆ A, IsCompact C → (0 : ℂ) ∉ C → ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → y t ∉ C := fun C hC hCc h0C => by
    refine hCc.induction_on (p := fun s => ∃ i, ∀ t, (∃ n, t ≤ T n) → T i < t → y t ∉ s) ⟨0, fun t _ _ h => h⟩
      (fun s s' hss ⟨i, hi⟩ => ⟨i, fun t ha ht h => hi t ha ht (hss h)⟩) ?_ fun o ho => ?_
    · rintro s s' ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨max i j, fun t ha ht h => h.elim (hi t ha ?_) (hj t ha ?_)⟩
      · exact (hT (le_max_left i j)).trans_lt ht
      · exact (hT (le_max_right i j)).trans_lt ht
    · obtain ⟨r, hr, i, hi⟩ := hloc o (hC ho) fun h => h0C (h ▸ ho)
      exact ⟨ball o r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds o hr), i, hi⟩
  obtain ⟨ε, hε, hεA⟩ := nhds_basis_closedBall.mem_iff.1 (hA.mem_nhds h0)
  obtain ⟨i, hi⟩ := key (sphere 0 ε) (sphere_subset_closedBall.trans hεA) (isCompact_sphere _ _) fun h => by
    rw [mem_sphere, dist_self] at h; exact hε.ne h
  obtain ⟨j, hj⟩ := key (K \ ball 0 ε) (sdiff_subset.trans hK) (hKc.diff isOpen_ball) fun h => h.2 (mem_ball_self hε)
  refine ⟨max i j, fun t ha ht h => ?_⟩
  refine hj t ha ((hT (le_max_right i j)).trans_lt ht) ⟨h, fun hb => ?_⟩
  obtain ⟨n₀, hn₀⟩ := ha
  obtain ⟨n, hn, hnn⟩ := ((hex _ hεA (isCompact_closedBall _ _)).and (eventually_ge_atTop n₀)).exists
  have htn : t ≤ T n := hn₀.trans (hT hnn)
  have hc : ContinuousOn (fun s => dist (y s) 0) (Icc t (T n)) :=
    continuous_dist.comp_continuousOn ((hy.mono fun s hs => ⟨n, hs.2⟩).prodMk continuousOn_const)
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc htn hc
    (show ε ∈ Icc (dist (y t) 0) (dist (y (T n)) 0) from
      ⟨(mem_ball.1 hb).le, (not_le.1 fun h => hn (mem_closedBall.2 h)).le⟩)
  exact hi s ⟨n, hs.2⟩ (((hT (le_max_left i j)).trans_lt ht).trans_le hs.1) hs'

end IGBlueprint.Lib.N37_1Fin
