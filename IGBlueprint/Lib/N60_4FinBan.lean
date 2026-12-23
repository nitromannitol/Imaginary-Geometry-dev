import IGBlueprint.Lib.N60_4FinBnd

/-!
# Node 60.4: `LimitStep`, the whole path has a band
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono isClosed_fill subset_fill ordered_of compl_fill frontier_eq_rim)

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair} {W : ℕ → BankPair} {σ : ℕ → ℝ} {K : ℝ}

theorem disk_one : closure disc = disk 0 1 := by
  show closure (pt '' ball (0 : ℂ) 1) = pt '' closedBall (0 : ℂ) 1
  rw [N29_5Fin.closure_pt_image isBounded_ball, closure_ball _ one_ne_zero]

theorem Lim.pole_off (L : Lim K X Z σ W) : pole ∉ X.trace := fun h => by
  rcases L.fresh.sub h with h | h
  · exact N47_2Fin.pole_cdisc (h ▸ L.fresh.start_cl)
  · exact finite_disc h rfl

/-- **The closed band is the filled path.** -/
theorem Lim.closed_fill (L : Lim K X Z σ W) : Z.closed = planarFill X.trace := by
  have hsub : ∀ n, planarFill (X.part 0 (σ n)).trace ⊆ planarFill X.trace := fun n => fill_mono (by
    rw [cut_trace X (L.mem n)]; exact image_mono (Icc_subset_Icc le_rfl (L.lt n).le))
  apply Subset.antisymm
  · rintro y (h | h)
    · obtain ⟨D, hD, hy⟩ := mem_iUnion₂.1 h
      rcases L.disk_or hD with ⟨-, a⟩ | ⟨-, -, -, -, a, -⟩
      · obtain ⟨n, hn⟩ := a.exists
        exact hsub n (interior_subset (L.d_int hn le_rfl hy))
      · exact a hy
    · exact subset_fill _ (h.elim (fun h => L.bk.sub h) fun h => L.bk.sub h)
  · intro y hy
    by_cases hyp : y = X.finish
    · exact hyp ▸ Or.inr (Or.inl (L.end_on .left))
    obtain ⟨c, r, hr, hO, hin⟩ := small_disk L.fresh (isOpen_compl_singleton (x := y)) (fun h => hyp h.symm)
    have hyB : y ∉ disk c r := fun h => hO h rfl
    obtain ⟨ρ, hρ, hρB⟩ := late_time X isOpen_interior hin
    -- a time after the first visit of `y`
    obtain ⟨t, ht, ht1, hty⟩ : ∃ t, ρ ≤ t ∧ t < 1 ∧ (y ∈ X.trace → ft X y ≤ t) := by
      by_cases h : y ∈ X.trace
      · exact ⟨max ρ (ft X y), le_max_left _ _, max_lt hρ.2 (L.ft_lt h hyp), fun _ => le_max_right _ _⟩
      · exact ⟨ρ, le_rfl, hρ.2, fun h' => absurd h' h⟩
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((L.cover_disk (hρ.1.trans ht) ht1).and (L.same t ht1)).and (L.late _ hin)).exists
    have hyn : y ∈ planarFill (X.part 0 (σ n)).trace \ disk c r := by
      rw [← h3.fill 1 ⟨(L.lt n).le, le_rfl⟩, StrongMarkov.part_zero_one']; exact ⟨hy, hyB⟩
    have hyc : y ∈ (W n).closed := L.fill_closed n ▸ hyn.1
    rcases hyc with h | h
    · obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.1 h
      by_cases hCt : ft X C.enter ≤ t
      · obtain ⟨D, hD, -, h4, -⟩ := h1 C hC hCt
        exact Or.inl (mem_biUnion hD (h4 hyC))
      · exfalso
        refine hyB (in_ball (disk_open hC) (fun h2 => ?_) hr.le ((L.d_front hC).trans ?_) hyC)
        · exact band_pole (L.band n) (interior_subset (L.d_int hC le_rfl h2))
        · rintro _ ⟨u, hu, rfl⟩
          exact interior_subset (hρB ⟨u, ⟨(ht.trans (not_le.1 hCt).le).trans hu.1, hu.2.trans (ft_mem _ _).2⟩, rfl⟩)
    · have key : ∀ s, y ∈ (W n s).trace → y ∈ (Z s).trace := fun s h => by
        have h4 := (L.bkn n).sub h
        exact (h2.2 s y h4 (hty h4)).1 h
      exact Or.inr (h.imp (key .left) (key .right))

/-- **The whole path has a band.** -/
theorem limitStep : LimitStep := by
  intro K X hK hX
  obtain ⟨Z, σ, W, L⟩ := exists_lim hX
  have he := L.closed_fill
  have hc : IsClosed Z.closed := he ▸ isClosed_fill (N9_8.isClosed_trace X)
  have hn : IsConnected Z.closedᶜ := by
    rw [he, compl_fill]
    exact isConnected_connectedComponentIn_iff.2 L.pole_off
  refine ⟨Z, ordered_of L.pre hc hn, he, ?_, fun h => absurd hK.2 (not_lt.2 h)⟩
  rw [he, disk_one, ← fill_disk 0 zero_le_one, ← disk_one]
  exact fill_mono (hX.sub.trans (insert_subset hX.start_cl subset_closure))

end IGBlueprint.Lib.N60_4Fin
