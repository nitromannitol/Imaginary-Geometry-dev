import IGBlueprint.Lib.N29_12FinStrip

/-!
# Node 40.3: a path which obeys the contact rule stays on its side

`f` is a proper line (a wall) and `b` a proper line (the path in the logarithmic plane). `no_exit`: if from the time `a` on
the contact rule of the height difference `D` holds at all contacts, and `D` does not allow a crossing in direction `e`,
then after a visit to the side from which such crossings come, `b` does not visit the other side. No statement is made about
the contact at the time `a` itself, nor about contacts before `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin (ex prj_zero Con)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)

variable {f b : ℝ → ℂ} {k D a : ℝ}

/-- The path shares no arc with the wall after the time `a`. -/
theorem no_shared (hf : ProperLine f) (hb : ProperLine b)
    (hR : ∀ s t, a < t → f s = b t → NR k D (ex f) (ex b) s t) {u v : ℝ} (hu : a < u) (huv : u < v) :
    ¬ b '' Icc u v ⊆ range f := by
  intro h
  obtain ⟨t, ht, s, hs, h1⟩ := exists_run (z := 0) hf hb.cont (locArc_line hb 0) huv h
  have h2 := hR s t (hu.trans_le ht.1) hs
  rw [prj_zero, prj_zero] at h1
  exact h1.elim h2.out h2.rev

/-- **No exit in a forbidden direction.** -/
theorem no_exit (hf : ProperLine f) (hb : ProperLine b)
    (hR : ∀ s t, a < t → f s = b t → NR k D (ex f) (ex b) s t) {e : Side} (he : ¬ Dir k D e)
    {t₀ t₁ : ℝ} (ha : a ≤ t₀) (h01 : t₀ < t₁) (h0 : b t₀ ∈ sd1 f e) : b t₁ ∉ sd1 f e.opp := by
  intro h1
  obtain ⟨hSo, hS'o, hdisj, hcov⟩ := (pair_sd f e).props hf
  set A := {t | t ∈ Icc t₀ t₁ ∧ b t ∈ sd1 f e} with hA
  have hAne : A.Nonempty := ⟨t₀, ⟨le_rfl, h01.le⟩, h0⟩
  have hAbdd : BddAbove A := ⟨t₁, fun t ht => ht.1.2⟩
  set ts := sSup A
  have hts0 : t₀ ≤ ts := le_csSup hAbdd ⟨⟨le_rfl, h01.le⟩, h0⟩
  have hts1 : ts ≤ t₁ := csSup_le hAne fun t ht => ht.1.2
  have hafter : ∀ t, ts < t → t ≤ t₁ → b t ∉ sd1 f e := fun t ht ht1 hS =>
    absurd (le_csSup hAbdd ⟨⟨hts0.trans ht.le, ht1⟩, hS⟩) (not_le.2 ht)
  have hbefore : ∀ ε > 0, ∃ q, ts - ε < q ∧ q ≤ ts ∧ b q ∈ sd1 f e := fun ε hε => by
    obtain ⟨q, hq, hlt⟩ := exists_lt_of_lt_csSup hAne (show ts - ε < ts by linarith)
    exact ⟨q, hlt, le_csSup hAbdd hq, hq.2⟩
  have h1S : b t₁ ∉ sd1 f e := fun h => Set.disjoint_left.1 hdisj h h1
  have hbS : b ts ∉ sd1 f e := by
    intro hS
    have hlt : ts < t₁ := lt_of_le_of_ne hts1 fun h => h1S (h ▸ hS)
    have h2 : ∀ᶠ t in 𝓝[>] ts, b t ∈ sd1 f e :=
      nhdsWithin_le_nhds (hb.cont.continuousAt.preimage_mem_nhds (hSo.mem_nhds hS))
    obtain ⟨t, h3, h4⟩ := (h2.and (Ioc_mem_nhdsGT hlt)).exists
    exact hafter t h4.1 h4.2 h3
  have hbS' : b ts ∉ sd1 f e.opp := by
    intro hS'
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 (hS'o.preimage hb.cont) ts hS'
    obtain ⟨q, hq1, hq2, hq3⟩ := hbefore ε hε
    exact Set.disjoint_left.1 hdisj hq3
      (h2 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
  have hbL : b ts ∈ range f := by
    by_contra hL
    exact hbS' ((pair_sd f e).mem hf hL hbS)
  obtain ⟨s, hs⟩ := hbL
  have hlt0 : t₀ < ts := lt_of_le_of_ne hts0 fun h => hbS (h ▸ h0)
  have hlt1 : ts < t₁ := lt_of_le_of_ne hts1 fun h => hbS' (h ▸ h1)
  have hR' := hR s ts (ha.trans_lt hlt0) hs
  have hsw : Switches b (sd1 f e) (sd1 f e.opp) ts := by
    constructor
    · refine frequently_iff.2 fun {U} hU => ?_
      obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show ts - 1 < ts by linarith)).1 hU
      obtain ⟨q, hq1, hq2, hq3⟩ := hbefore (ts - l) (by have : l < ts := hl; linarith)
      exact ⟨q, hlU ⟨by linarith, lt_of_le_of_ne hq2 fun h => hbS (h ▸ hq3)⟩, hq3⟩
    · refine frequently_iff.2 fun {U} hU => ?_
      obtain ⟨r, hr, hrU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt1).1 hU
      have hr' : ts < r := hr
      set m := min r t₁ with hm
      have hm1 : ts < m := lt_min hr' hlt1
      have h2 := no_shared hf hb hR (u := ts + (m - ts) / 3) (v := ts + (m - ts) / 2)
        (by linarith [ha.trans_lt hlt0]) (by linarith)
      obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := not_subset.1 h2
      have h4 : ts < q := by linarith [hq.1]
      have h5 : q < m := by linarith [hq.2]
      exact ⟨q, hrU ⟨h4, h5.trans_le (min_le_left _ _)⟩,
        (pair_sd f e).mem hf h3 (hafter q h4 (h5.le.trans (min_le_right _ _)))⟩
  obtain ⟨F, hF⟩ := exists_flat (x := prj 0 f) (s := s) (locArc_line hf 0 s)
  have h4 := (switched_iff hf hb.cont hs hF e).2 hsw
  rw [prj_zero] at hF h4
  exact he (hR'.dir e F hF h4)

/-- After a visit to the good side at the time `a` or later the path stays in the closure of this side. -/
theorem stays (hf : ProperLine f) (hb : ProperLine b)
    (hR : ∀ s t, a < t → f s = b t → NR k D (ex f) (ex b) s t) {e : Side} (he : ¬ Dir k D e)
    {t₀ t : ℝ} (ha : a ≤ t₀) (h0 : b t₀ ∈ sd1 f e) (ht : t₀ ≤ t) : b t ∈ closure (sd1 f e) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact subset_closure h0
  have h1 := no_exit hf hb hR he ha ht h0
  by_cases hL : b t ∈ range f
  · have h2 := hf.subset_closure_sides hL
    cases e
    · exact h2.1
    · exact h2.2
  · by_contra h3
    exact h1 ((pair_sd f e).mem hf hL fun h => h3 (subset_closure h))

/-- A point of the closed side off the wall is in the open side. -/
theorem mem_side (hf : ProperLine f) {e : Side} {z : ℂ} (h : z ∈ closure (sd1 f e)) (hz : z ∉ range f) :
    z ∈ sd1 f e := by
  obtain ⟨-, hS'o, hdisj, -⟩ := (pair_sd f e).props hf
  by_contra h1
  exact Set.disjoint_left.1 (hdisj.closure_left hS'o) h ((pair_sd f e).mem hf hz h1)

/-! ### The height differences of the two walls -/

theorem same_dir {e e' : Side} (h : Dir k D e) (h' : Dir k D e') : e = e' := h.unique h'

/-- Against the lower wall only crossings from below to above are allowed. -/
theorem not_dir_left (h1 : -π * chi k < D) (h2 : D < 0) : ¬ Dir k D .left := fun h => by
  have h3 : Dir k D .right := ⟨0, by
    show (1 : ℝ) * _ ∈ _
    constructor <;> push_cast <;> linarith⟩
  exact Side.noConfusion (h.unique h3)

/-- Against the upper wall only crossings from above to below are allowed. -/
theorem not_dir_right (h1 : 0 < D) (h2 : D < π * chi k) : ¬ Dir k D .right := fun h => by
  have h3 : Dir k D .left := ⟨0, by
    show (-1 : ℝ) * _ ∈ _
    constructor <;> push_cast <;> linarith⟩
  exact Side.noConfusion (h.unique h3)

theorem not_multiple (hk : 0 < chi k) (h0 : D ≠ 0) (h : |D| < π * chi k) : ¬ ∃ n : ℤ, D = n * period k := by
  rintro ⟨n, rfl⟩
  have hP : period k = 2 * (π * chi k) := by show 2 * π * chi k = _; ring
  have hc : 0 < π * chi k := mul_pos Real.pi_pos hk
  have hn : n ≠ 0 := fun h => h0 (by rw [h]; simp)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_mul, hP, abs_of_pos (by linarith : 0 < 2 * (π * chi k))] at h
  nlinarith

end IGBlueprint.Lib.N40_3Fin
