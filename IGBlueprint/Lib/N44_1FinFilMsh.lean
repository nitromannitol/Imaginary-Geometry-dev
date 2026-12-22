import IGBlueprint.Lib.N44_1FinFilTip

/-!
# Node 44.1, FillStep: finitely many cuts leave only small gaps

`sep`: two different points of the closed disc have neighbourhoods such that no connected set which misses finitely many given cuts
meets both. With compactness this gives `mesh`: two seeds with none of finitely many seeds between them are close.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc arcInt)

variable {z : SeedList} {a : Side → ℕ → Curve}

namespace Legs

variable (L : Legs z a)
include L

theorem trap_ball {r : ℝ} (hr : r < 1) : ∃ M : Finset ℕ, ∀ G : Set ℂ, IsPreconnected G → (G ∩ closedBall 0 r).Nonempty →
    (∀ k ∈ M, Disjoint G (cutX a k)) → G ⊆ ball 0 ((1 + r) / 2) := by
  classical
  refine IsCompact.induction_on (isCompact_closedBall (0 : ℂ) r)
    (p := fun S => ∃ M : Finset ℕ, ∀ G : Set ℂ, IsPreconnected G → (G ∩ S).Nonempty →
      (∀ k ∈ M, Disjoint G (cutX a k)) → G ⊆ ball 0 ((1 + r) / 2)) ?_ ?_ ?_ ?_
  · exact ⟨∅, fun G _ h => by simp at h⟩
  · rintro S T hST ⟨M, h⟩
    exact ⟨M, fun G hG h1 => h G hG (h1.mono (inter_subset_inter_right _ hST))⟩
  · rintro S T ⟨M, h⟩ ⟨N, h'⟩
    refine ⟨M ∪ N, fun G hG h1 h2 => ?_⟩
    rw [inter_union_distrib_left] at h1
    rcases h1 with ⟨x, hx | hx⟩
    · exact h G hG ⟨x, hx⟩ fun k hk => h2 k (Finset.mem_union_left _ hk)
    · exact h' G hG ⟨x, hx⟩ fun k hk => h2 k (Finset.mem_union_right _ hk)
  · intro x hx
    have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
    obtain ⟨V, hV, M, h⟩ := L.trap (x := x) (by linarith) (W := ball 0 ((1 + r) / 2))
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, M, h⟩

theorem sep {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hpq : p ≠ q) : ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∃ M : Finset ℕ,
    ∀ G : Set ℂ, IsPreconnected G → G ⊆ ball 0 2 → (∀ k ∈ M, Disjoint G (cutX a k)) →
      ¬ ((G ∩ U).Nonempty ∧ (G ∩ V).Nonempty) := by
  classical
  have hd : 0 < dist p q / 2 := half_pos (dist_pos.2 hpq)
  have hdis : Disjoint (ball p (dist p q / 2)) (ball q (dist p q / 2)) := ball_disjoint_ball (by linarith)
  rcases hp.lt_or_eq with hp1 | hp1
  · obtain ⟨U, hU, M, h⟩ := L.trap hp1 (ball_mem_nhds p hd)
    refine ⟨U, hU, _, ball_mem_nhds q hd, M, fun G hG _ hM hne => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hne.2
    exact disjoint_left.1 hdis (h G hG hne.1 hM hx) hx'
  rcases hq.lt_or_eq with hq1 | hq1
  · obtain ⟨V, hV, M, h⟩ := L.trap hq1 (ball_mem_nhds q hd)
    refine ⟨_, ball_mem_nhds p hd, V, hV, M, fun G hG _ hM hne => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hne.1
    exact disjoint_left.1 hdis hx' (h G hG hne.2 hM hx)
  -- both points on the circle
  obtain ⟨e, he, hle⟩ := exists_ell hp1 hq1 hpq
  obtain ⟨e', he', hle'⟩ := exists_ell hq1 hp1 hpq.symm
  obtain ⟨s, i, hi⟩ := L.exists_foot (O := {x | 0 < ell p q x}) (isOpen_lt continuous_const (continuous_ell p q)) he hle
  obtain ⟨s', j, hj⟩ := L.exists_foot (O := {x | 0 < ell q p x}) (isOpen_lt continuous_const (continuous_ell q p)) he' hle'
  have hi : 0 < ell p q (cayley (a s i).finish) := hi
  have hj : ell p q (cayley (a s' j).finish) < 0 := by
    have h1 : 0 < ell q p (cayley (a s' j).finish) := hj
    rw [ell_swap p q] at h1; linarith
  obtain ⟨r, hr, w, hw, hY⟩ := L.tips s s' i j (fun h => by rw [h] at hi; linarith)
  have n2 : ∀ x : ℂ, ‖x‖ = 1 → ‖2 * x‖ = 2 := fun x hx => by rw [norm_mul, hx]; norm_num
  have ni := norm_shore (L.finish s i)
  have nj := norm_shore (L.finish s' j)
  have hray : ∀ {t : ℝ} {x : ℂ}, 1 ≤ t → ‖x‖ = 1 → ‖(t : ℂ) * x‖ = t := fun {t x} ht hx => by
    rw [norm_mul, hx, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]
  have hin : arcInt w ⊆ ball 0 2 := by
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra h
    have h := not_lt.1 h
    obtain ⟨t, ht, h1⟩ := (hY x (image_mono Ioo_subset_Icc_self hx)).2 (by linarith)
    rcases h1 with h1 | h1
    · have h2 : t = 2 := le_antisymm ht.2 (by rw [h1, hray ht.1 ni] at h; exact h)
      rw [h2] at h1; push_cast at h1
      exact hw.left_not_mem_arcInt (h1 ▸ hx)
    · have h2 : t = 2 := le_antisymm ht.2 (by rw [h1, hray ht.1 nj] at h; exact h)
      rw [h2] at h1; push_cast at h1
      exact hw.right_not_mem_arcInt (h1 ▸ hx)
  obtain ⟨B, C, S⟩ := split_of (p := 2 * p) (q := 2 * q) hw (n2 _ ni) (n2 _ nj) hin (n2 _ hp1) (n2 _ hq1)
    (by rw [ell_two]; linarith) (by rw [ell_two]; linarith)
  have off : ∀ x : ℂ, ‖x‖ = 1 → ell p q x = 0 → ∀ t ∈ Ico (1 : ℝ) 2, t * x ∉ arc w := by
    intro x hx h0 t ht h
    obtain ⟨t', ht', h1⟩ := (hY _ h).2 (by rw [hray ht.1 hx]; exact ht.1)
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith [ht.1] : t ≠ 0)
    rcases h1 with h1 | h1
    · have h2 := congrArg norm h1
      rw [hray ht.1 hx, hray ht'.1 ni] at h2
      rw [← h2] at h1
      rw [mul_left_cancel₀ ht0 h1] at h0; linarith
    · have h2 := congrArg norm h1
      rw [hray ht.1 hx, hray ht'.1 nj] at h2
      rw [← h2] at h1
      rw [mul_left_cancel₀ ht0 h1] at h0; linarith
  have hpB : p ∈ B := S.radial hp1 (off p hp1 (ell_left p q))
  have hqC : q ∈ C := S.symm.radial hq1 (off q hq1 (ell_right p q))
  obtain ⟨M, hM⟩ := L.trap_ball hr
  refine ⟨B ∩ (closedBall 0 ((1 + r) / 2))ᶜ, (S.openB.inter isClosed_closedBall.isOpen_compl).mem_nhds
    ⟨hpB, fun h => by have := mem_closedBall_zero_iff.1 h; linarith⟩, C, S.openC.mem_nhds hqC, M ∪ {i, j}, fun G hG hGb hk hne => ?_⟩
  obtain ⟨⟨u, hu, hu', hu''⟩, v, hv, hv'⟩ := hne
  have hGY : Disjoint G (arc w) := disjoint_left.2 fun g hg hgY => by
    rcases (hY g hgY).1 with h1 | h1 | h1
    · exact hu'' (ball_subset_closedBall (hM G hG ⟨g, hg, mem_closedBall_zero_iff.2 h1⟩
        (fun k hk' => hk k (Finset.mem_union_left _ hk')) hu))
    · exact disjoint_left.1 (hk i (by simp)) hg h1
    · exact disjoint_left.1 (hk j (by simp)) hg h1
  rcases S.side hG hGb hGY with h | h
  · exact disjoint_left.1 S.disj (h hv) hv'
  · exact disjoint_left.1 S.disj hu' (h hu)

/-- **Finitely many cuts leave only small gaps.** -/
theorem mesh {ε : ℝ} (hε : 0 < ε) : ∃ M : Finset ℕ, ∀ i j, before z a i j → (∀ k ∈ M, ¬ (before z a i k ∧ before z a k j)) →
    dist (seed z i) (seed z j) < ε := by
  classical
  set K : Set (ℂ × ℂ) := (closedBall 0 1 ×ˢ closedBall 0 1) ∩ {x | ε ≤ dist x.1 x.2}
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, ∀ G : Set ℂ, IsPreconnected G → G ⊆ ball 0 2 → (∀ k ∈ M, Disjoint G (cutX a k)) →
      ∀ x ∈ closure G, ∀ y ∈ closure G, (x, y) ∉ K := by
    refine IsCompact.induction_on hK
      (p := fun S => ∃ M : Finset ℕ, ∀ G : Set ℂ, IsPreconnected G → G ⊆ ball 0 2 → (∀ k ∈ M, Disjoint G (cutX a k)) →
        ∀ x ∈ closure G, ∀ y ∈ closure G, (x, y) ∉ S) ?_ ?_ ?_ ?_
    · exact ⟨∅, fun G _ _ _ x _ y _ h => h⟩
    · rintro S T hST ⟨M, h⟩
      exact ⟨M, fun G h1 h2 h3 x hx y hy hxy => h G h1 h2 h3 x hx y hy (hST hxy)⟩
    · rintro S T ⟨M, h⟩ ⟨N, h'⟩
      refine ⟨M ∪ N, fun G h1 h2 h3 x hx y hy hxy => ?_⟩
      rcases hxy with hxy | hxy
      · exact h G h1 h2 (fun k hk => h3 k (Finset.mem_union_left _ hk)) x hx y hy hxy
      · exact h' G h1 h2 (fun k hk => h3 k (Finset.mem_union_right _ hk)) x hx y hy hxy
    · rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, hpq⟩
      obtain ⟨U, hU, V, hV, M, h⟩ := L.sep (mem_closedBall_zero_iff.1 hp) (mem_closedBall_zero_iff.1 hq) (fun e => by
        have e : p = q := e
        have h1 : ε ≤ dist p q := hpq
        rw [e, dist_self] at h1; linarith)
      refine ⟨interior U ×ˢ interior V, mem_nhdsWithin_of_mem_nhds
        (prod_mem_nhds (interior_mem_nhds.2 hU) (interior_mem_nhds.2 hV)), M, fun G h1 h2 h3 x hx y hy hxy => h G h1 h2 h3 ⟨?_, ?_⟩⟩
      · obtain ⟨g, hg, hg'⟩ := mem_closure_iff.1 hx _ isOpen_interior hxy.1
        exact ⟨g, hg', interior_subset hg⟩
      · obtain ⟨g, hg, hg'⟩ := mem_closure_iff.1 hy _ isOpen_interior hxy.2
        exact ⟨g, hg', interior_subset hg⟩
  refine ⟨M, fun i j hij hk => ?_⟩
  by_contra h
  exact hM (gap a i j) (L.gap_conn (L.ne_of_before hij)) (L.gap_ball i j) (fun k hk' => L.gap_off (hk k hk')) _ (L.gap_left hij) _
    (L.gap_right hij) ⟨⟨mem_closedBall_zero_iff.2 (L.seed_le i), mem_closedBall_zero_iff.2 (L.seed_le j)⟩, not_lt.1 h⟩

end Legs

end IGBlueprint.Lib.N44_1Fin
