import IGBlueprint.Lib.N79HalfDiscLine

/-!
# Step 1a of 79.1, `CodeStep`: a stop as a limit of stops

`through_limit`: closed sets `C n` with edges `K n` grow and exhaust the complement of `V` along the curve `c`. Then the curve up to the
first visit of `K n` tends to the curve up to the first visit of `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint

local notation "𝕀" => Icc (0 : ℝ) 1

theorem through_limit {c : Curve} {V : Set Sph} {K C : ℕ → Set Sph} (hC : ∀ n, IsClosed (C n))
    (h0 : ∀ n, c.run 0 ∈ C n \ K n) (hrel : ∀ n, ∃ W, IsOpen W ∧ C n \ K n ⊆ W ∧ ∀ u ∈ c.trace, u ∈ W → u ∈ C n \ K n)
    (hmono : ∀ n, C n ⊆ C (n + 1) \ K (n + 1)) (hV : ∀ n, Disjoint (C n) V) (hcov : ∀ u ∈ c.trace, u ∉ V → ∃ n, u ∈ C n) :
    Tendsto (fun n => c.through (K n)) atTop (𝓝 (c.through V)) := by
  have hbdd : ∀ A : Set Sph, BddBelow (insert (1 : ℝ) {s ∈ 𝕀 | c.run s ∈ A}) := fun A =>
    ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩
  have hrun : ContinuousOn c.run 𝕀 := N1_2.continuousOn_run c
  set T := c.firstTime V with hT
  have hT1 : T ≤ 1 := csInf_le (hbdd _) (mem_insert _ _)
  -- a path which leaves the cap meets the edge before
  have hmeet : ∀ n, ∀ s ∈ 𝕀, c.run s ∉ C n → ∃ s' ∈ 𝕀, s' ≤ s ∧ c.run s' ∈ K n := by
    intro n s hs hout
    by_contra hcon
    push Not at hcon
    obtain ⟨W, hW, hCW, hWC⟩ := hrel n
    have hsub : Icc (0 : ℝ) s ⊆ 𝕀 := Icc_subset_Icc le_rfl hs.2
    have hconn : IsPreconnected (c.run '' Icc 0 s) := isPreconnected_Icc.image _ (hrun.mono hsub)
    have hcover : c.run '' Icc 0 s ⊆ W ∪ (C n)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases h : c.run u ∈ C n
      · exact Or.inl (hCW ⟨h, hcon u (hsub hu) hu.2⟩)
      · exact Or.inr h
    obtain ⟨x, hx, h1, h2⟩ := hconn W (C n)ᶜ hW (hC n).isOpen_compl hcover
      ⟨c.run 0, ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩, hCW (h0 n)⟩ ⟨c.run s, ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩, hout⟩
    exact h2 (hWC x (image_mono hsub hx) h1).1
  have hle : ∀ n, c.firstTime (K n) ≤ T := by
    intro n
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hout⟩)
    · exact csInf_le (hbdd _) (mem_insert _ _)
    obtain ⟨s', hs', hle', hm⟩ := hmeet n s hs fun h => disjoint_left.1 (hV n) h hout
    exact (csInf_le (hbdd _) (mem_insert_of_mem _ ⟨hs', hm⟩)).trans hle'
  have hCm : Monotone C := monotone_nat_of_le_succ fun n => (hmono n).trans sdiff_subset
  have hge : ∀ T' < T, ∀ᶠ n in atTop, T' ≤ c.firstTime (K n) := by
    intro T' hT'
    have hsub : Icc (0 : ℝ) T' ⊆ 𝕀 := Icc_subset_Icc le_rfl (hT'.le.trans hT1)
    have hin : ∀ s ∈ Icc (0 : ℝ) T', c.run s ∉ V := fun s hs h =>
      absurd (csInf_le (hbdd _) (mem_insert_of_mem _ ⟨hsub hs, h⟩)) (not_le.2 (hs.2.trans_lt hT'))
    choose W hW hCW hWC using hrel
    have hcpt : IsCompact (c.run '' Icc 0 T') := isCompact_Icc.image_of_continuousOn (hrun.mono hsub)
    obtain ⟨F, hF⟩ := hcpt.elim_finite_subcover (fun n => W n) hW (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨n, hn⟩ := hcov _ ⟨s, hsub hs, rfl⟩ (hin s hs)
      exact mem_iUnion.2 ⟨n + 1, hCW _ (hmono n hn)⟩)
    obtain ⟨N, hN⟩ := F.exists_le
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hk⟩)
    · exact hT'.le.trans hT1
    by_contra hlt
    have hs' : s ∈ Icc (0 : ℝ) T' := ⟨hs.1, (not_le.1 hlt).le⟩
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hF ⟨s, hs', rfl⟩)
    have h1 := (hWC i _ ⟨s, hs, rfl⟩ hsi).1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (hmono m (hCm ((hN i hi).trans (by omega)) h1)).2 hk
  refine HalfDiscLine.tendsto_part c (tendsto_order.2 ⟨fun y hy => ?_, fun y hy => .of_forall fun n => (hle n).trans_lt hy⟩)
  obtain ⟨T', h1, h2⟩ := exists_between hy
  filter_upwards [hge T' h2] with n hn
  exact h1.trans_le hn

end IGBlueprint.Lib.N79_1PosSta
