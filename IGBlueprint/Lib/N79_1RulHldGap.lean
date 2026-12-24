import IGBlueprint.Lib.N79_1RulHldDev

/-!
# Step 1b of 79.1, `HoldStep`: the region between a line and its new beginning

`Dev.gap_loop`, `Dev.tail_off`, `Dev.run_right` (see `N79_1RulHldDev`), and `above_dev`: two ordered lines with new beginnings at
one common height, the lower one going down to it and the upper one up, are ordered again.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N29_1 N29_5Fin

variable {f g : ℝ → ℂ} {e e' s₀ s₀' H : ℝ}

/-- A point of an initial arc of a line. -/
theorem mem_initial {k : ℝ → ℂ} {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) {z : ℂ} (h : pk z ∈ lineArc k '' Icc 0 σ) :
    ∃ s ≤ lt σ, k s = z := by
  obtain ⟨t, ht, he⟩ := h
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ⟨ht.1, ht.2.trans hσ.2.le⟩ (he ▸ pk_mem z)
  rw [lineArc_mid ht1] at he
  exact ⟨lt t, lt_strictMono.monotoneOn ht1 hσ ht.2, pk_injective he⟩

theorem one_notMem_initial {k : ℝ → ℂ} {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) : (1 : ℂ) ∉ lineArc k '' Icc 0 σ := by
  rintro ⟨t, ht, he⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, lineArc_zero] at he
    have := congrArg Complex.re he
    norm_num at this
  · exact one_notMem_Diam (he ▸ lineArc_mem ⟨h, ht.2.trans_lt hσ.2⟩)

namespace Dev

variable (D : Dev f e s₀ H)
include D

/-- The boundary of the region between `f` and the new line uses only the two beginnings. -/
theorem gap_loop (hb : Below f (dev f s₀ H)) {σ τ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hσ' : lt σ = s₀) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hτ' : lt τ = 1) {z : ℂ} (hz : z ∈ Gap f (dev f s₀ H)) :
    ∃ J : Set ℂ, LQGMetric.JordanMap.IsJordanCurve J ∧
      J ⊆ lineArc f '' Icc 0 σ ∪ lineArc (dev f s₀ H) '' Icc 0 τ ∧ pk z ∈ jordanIn J ∧
      jordanIn J ⊆ pk '' Gap f (dev f s₀ H) := by
  have hg := D.dev_proper
  obtain ⟨a, b, c, d, C, hz', -⟩ := exists_cell D.proper hg hb hz
  have hb1 : b ≤ σ := by
    by_contra h
    have h := not_le.1 h
    obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt C.slt h)
    have h1 := (le_max_left _ _).trans_lt hm1
    have h2 := (le_max_right _ _).trans_lt hm1
    have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨hσ.1.trans h2, hm2.trans_le C.s1⟩
    have h3 : s₀ < lt m := hσ' ▸ lt_strictMono hσ hmI h2
    obtain ⟨n, hn, hn'⟩ := N29_5Fin.exists_lt (lt m - s₀ + 1)
    refine C.free m ⟨h1, hm2⟩ n ⟨hn.1.le, hn.2.le⟩ ?_
    rw [lineArc_mid hmI, lineArc_mid hn, hn', dev_right D.re0 (by linarith)]
    congr 2; ring
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨C.s0.trans_lt C.slt, hb1.trans_lt hσ.2⟩
  have hd1 : d ≤ τ := by
    by_contra h
    have h := not_le.1 h
    have he := C.closing
    have hdI : d ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam C.t1I (he ▸ lineArc_mem hbI)
    have h3 : 1 < lt d := hτ' ▸ lt_strictMono hτ hdI h
    rw [lineArc_mid hbI, lineArc_mid hdI, dev_right D.re0 h3.le] at he
    have h4 := D.proper.inj (pk_injective he)
    have h5 : lt b ≤ s₀ := hσ' ▸ lt_strictMono.monotoneOn hbI hσ hb1
    linarith
  exact ⟨_, C.jordan D.proper hg, union_subset_union (image_mono (Icc_subset_Icc C.s0 hb1)) (image_mono (Icc_subset_Icc C.t0 hd1)),
    hz', C.inside_gap D.proper hg hb⟩

/-- Later points of `f` are not in the closure of the region. -/
theorem tail_off (hb : Below f (dev f s₀ H)) {s : ℝ} (hs : s₀ < s) : f s ∉ closure (Gap f (dev f s₀ H)) := by
  intro hcl
  obtain ⟨σ, hσ, hσ'⟩ := N29_5Fin.exists_lt s₀
  obtain ⟨τ, hτ, hτ'⟩ := N29_5Fin.exists_lt 1
  set L := lineArc f '' Icc 0 σ ∪ lineArc (dev f s₀ H) '' Icc 0 τ with hL
  have hLc : IsClosed L := ((isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn D.proper).mono
    (Icc_subset_Icc le_rfl hσ.2.le))).union (isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn D.dev_proper).mono
    (Icc_subset_Icc le_rfl hτ.2.le)))).isClosed
  have hnot : pk (f s) ∈ Lᶜ := by
    rintro (h | h)
    · obtain ⟨t, ht, he⟩ := mem_initial hσ h
      have := D.proper.inj he
      rw [hσ'] at ht; linarith
    · obtain ⟨t, ht, he⟩ := mem_initial hτ h
      exact D.tail_ne hs (hτ' ▸ ht) he.symm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hLc.isOpen_compl _ hnot
  obtain ⟨z, hz1, hz2⟩ := _root_.mem_closure_iff.1 hcl _ (isOpen_ball.preimage continuous_pk) (mem_ball_self hε)
  obtain ⟨J, hJ, hJL, hzJ, hJg⟩ := D.gap_loop hb hσ hσ' hτ hτ' hz2
  have h1 := InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ (convex_ball _ _).isPreconnected
    (Set.disjoint_left.2 fun w hw hwJ => hball hw (hJL hwJ)) ⟨pk z, hz1, hzJ⟩
  have h2 := pk_image_iff.1 (hJg (h1 (mem_ball_self hε)))
  exact (range_notMem_sides D.proper s).1 h2.1

/-- From a point of the region in the open right half-plane one meets the beginning of `f` on the right. -/
theorem run_right (hb : Below f (dev f s₀ H)) {z : ℂ} (hz : z ∈ Gap f (dev f s₀ H)) (hre : 0 < z.re) :
    ∃ r : ℝ, 0 < r ∧ (∃ s < s₀, f s = z + (r : ℂ)) ∧ ∀ r' ∈ Ico 0 r, z + (r' : ℂ) ∈ Gap f (dev f s₀ H) := by
  obtain ⟨σ, hσ, hσ'⟩ := N29_5Fin.exists_lt s₀
  obtain ⟨τ, hτ, hτ'⟩ := N29_5Fin.exists_lt 1
  obtain ⟨J, hJ, hJL, hzJ, hJg⟩ := D.gap_loop hb hσ hσ' hτ hτ' hz
  have hcont : Continuous fun r : ℝ => pk (z + (r : ℂ)) := continuous_pk.comp (by fun_prop)
  have hJc : IsClosed J := by
    have := InteractingSLE.WangWu.frontier_jordanIn hJ
    rw [← this]; exact isClosed_frontier
  have inside : ∀ S : Set ℝ, IsPreconnected S → 0 ∈ S → (∀ r ∈ S, pk (z + (r : ℂ)) ∉ J) →
      ∀ r ∈ S, pk (z + (r : ℂ)) ∈ jordanIn J := by
    intro S hS h0 hSJ r hr
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ (hS.image _ hcont.continuousOn)
      (Set.disjoint_left.2 ?_) ⟨_, ⟨0, h0, rfl⟩, by simpa using hzJ⟩ ⟨r, hr, rfl⟩
    rintro _ ⟨u, hu, rfl⟩; exact hSJ u hu
  set T : Set ℝ := Ici 0 ∩ (fun r : ℝ => pk (z + (r : ℂ))) ⁻¹' J with hT
  have hTc : IsClosed T := isClosed_Ici.inter (hJc.preimage hcont)
  have hTn : T.Nonempty := by
    by_contra hne
    have h1 := inside (Ici 0) isPreconnected_Ici (mem_Ici.2 le_rfl) fun r hr hrJ => hne ⟨r, hr, hrJ⟩
    have h2 : Tendsto (fun r : ℝ => pk (z + (r : ℂ))) atTop (𝓝 1) :=
      tendsto_pk_right (by simpa using tendsto_atTop_add_const_left _ z.re tendsto_id)
    have h3 : (1 : ℂ) ∈ closure (jordanIn J) :=
      mem_closure_of_tendsto h2 ((eventually_ge_atTop 0).mono fun r hr => h1 r hr)
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at h3
    rcases h3 with h3 | h3
    · exact one_notMem_Diam (image_subset_Diam _ (hJg h3))
    · rcases hJL h3 with h4 | h4
      · exact one_notMem_initial hσ h4
      · exact one_notMem_initial hτ h4
  have hbd : BddBelow T := ⟨0, fun r hr => hr.1⟩
  have hr := hTc.csInf_mem hTn hbd
  set r := sInf T with hrdef
  have hr0 : 0 < r := by
    rcases (mem_Ici.1 hr.1).eq_or_lt with h | h
    · exact absurd (show pk z ∈ J by have := hr.2; rw [← h] at this; simpa using this) hzJ.1
    · exact h
  refine ⟨r, hr0, ?_, fun r' hr' => ?_⟩
  · have hre' : 0 < (z + (r : ℂ)).re := by simp; linarith
    rcases hJL hr.2 with h | h
    · obtain ⟨s, hs, he⟩ := mem_initial hσ h
      rw [hσ'] at hs
      rcases hs.eq_or_lt with h' | h'
      · rw [← he, h', D.re0] at hre'; exact absurd hre' (lt_irrefl _)
      · exact ⟨s, h', he⟩
    · obtain ⟨t, ht, he⟩ := mem_initial hτ h
      have := dev_re (f := f) (s₀ := s₀) (H := H) (hτ' ▸ ht : t ≤ 1)
      rw [he] at this; linarith
  · have := inside (Ico 0 r) isPreconnected_Ico ⟨le_rfl, hr0⟩
      (fun u hu huJ => absurd (csInf_le hbd (⟨hu.1, huJ⟩ : u ∈ T)) (not_le.2 hu.2)) r' hr'
    exact pk_image_iff.1 (hJg this)

/-- If the new beginning starts at time 0, the region is in the left half-plane. -/
theorem gap_left (hb : Below f (dev f s₀ H)) (h0 : s₀ = 0) {z : ℂ} (hz : z ∈ Gap f (dev f s₀ H)) : z.re ≤ 0 := by
  by_contra h
  obtain ⟨r, hr, ⟨s, hs, he⟩, -⟩ := D.run_right hb hz (not_le.1 h)
  have h1 := D.neg (h0 ▸ hs)
  rw [he] at h1
  simp at h1
  linarith [not_le.1 h]

end Dev

/-- **Two ordered lines with new beginnings at one height between them are ordered.** -/
theorem above_dev (D : Dev f e s₀ H) (D' : Dev g e' s₀' H) (h1 : e ≤ (f s₀).im) (h2 : (f s₀).im < H) (h3 : H < (g s₀').im)
    (hfg : Below f g)
    (hoff : s₀ = 0 ∨ ∀ s, s₀' ≤ s → (g s).re = 0 → (g s).im ∉ Icc (f s₀).im H)
    (hend : ∃ s, s₀' ≤ s ∧ g s ∈ upSet (dev f s₀ H)) : Above (dev f s₀ H) (dev g s₀' H) := by
  have hF := D.dev_proper
  have hab := D.above h1 h2
  have hb : Below f (dev f s₀ H) := below_of_up D.proper hF hab
  have hcl := hF.subset_closure_sides
  have oD := hF.sides.2.1
  have oU := hF.sides.1
  -- points of `g` which are strictly below the new line are near the region
  have near : ∀ s, g s ∈ downSet (dev f s₀ H) → g s ∈ closure (Gap f (dev f s₀ H)) := by
    intro s hs
    have h4 : g s ∈ closure (upSet f) := (mem_closure_upSet D.proper).2 (hfg.up D'.proper s)
    rw [_root_.mem_closure_iff] at h4 ⊢
    intro O hO hgO
    obtain ⟨w, hw1, hw2⟩ := h4 _ (hO.inter oD) ⟨hgO, hs⟩
    exact ⟨w, hw1.1, hw2, hw1.2⟩
  have tail : ∀ s, s₀' ≤ s → g s ∉ downSet (dev f s₀ H) := by
    rcases hoff with h0 | hoff
    · intro s hs hd
      have hpos := D'.pos s (D'.s0.trans hs)
      have h4 : g s ∉ downSet f := hfg.up D'.proper s
      by_cases h5 : g s ∈ upSet f
      · have h6 : g s ∈ Gap f (dev f s₀ H) := ⟨h5, hd⟩
        have h7 : IsOpen (Gap f (dev f s₀ H)) := D.proper.sides.1.inter oD
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h7 _ h6
        have h8 := D.gap_left hb h0 (hball (show g s + ((ε / 2 : ℝ) : ℂ) ∈ ball (g s) ε by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith))
        simp at h8
        linarith
      · obtain ⟨u, hu⟩ := mem_range_of_notMem D.proper h5 h4
        rcases lt_or_ge u s₀ with h6 | h6
        · have := D.neg (h0 ▸ h6); rw [hu] at this; linarith
        · have h9 : g s ∈ range (dev f s₀ H) := D.range_iff.2 (Or.inr (Or.inr ⟨u, h6, hu⟩))
          obtain ⟨v, hv⟩ := h9
          exact (range_notMem_sides hF v).2 (hv ▸ hd)
    · -- the times of such points form an open and closed set
      obtain ⟨s₁, hs₁, hup⟩ := hend
      have hsub : g '' Ici s₀' ⊆ upSet (dev f s₀ H) ∪ range (dev f s₀ H) ∪ downSet (dev f s₀ H) := by
        intro w _
        by_cases a : w ∈ upSet (dev f s₀ H)
        · exact Or.inl (Or.inl a)
        by_cases b : w ∈ downSet (dev f s₀ H)
        · exact Or.inr b
        exact Or.inl (Or.inr (mem_range_of_notMem hF a b))
      set A : Set ℝ := {s | s₀' ≤ s ∧ g s ∈ downSet (dev f s₀ H)} with hA
      have hAcl : ∀ s, s₀' ≤ s → s ∈ closure A → s ∈ A := by
        intro s hs hsA
        refine ⟨hs, ?_⟩
        by_contra hd
        have h4 : g s ∈ closure (Gap f (dev f s₀ H)) := by
          have := mem_closure_image (D'.proper.cont.continuousAt (x := s)) hsA
          refine closure_minimal ?_ isClosed_closure this
          rintro _ ⟨u, hu, rfl⟩; exact near u hu.2
        have h5 : g s ∉ upSet (dev f s₀ H) := fun h => by
          obtain ⟨w, hw1, hw2⟩ := _root_.mem_closure_iff.1 h4 _ oU h
          exact Set.disjoint_left.1 hF.sides.2.2.1 hw1 hw2.2
        obtain ⟨u, hu⟩ := mem_range_of_notMem hF h5 hd
        have hpos := D'.pos s (D'.s0.trans hs)
        rcases lt_or_ge 1 u with h6 | h6
        · rw [dev_right D.re0 h6.le] at hu
          exact D.tail_off hb (show s₀ < s₀ + (u - 1) by linarith) (hu ▸ h4)
        · have h7 : (g s).re = 0 := le_antisymm (hu ▸ dev_re h6) hpos
          refine hoff s hs h7 ?_
          rcases le_total u 0 with h8 | h8
          · rw [← hu, dev_left h8]; simpa using h2.le
          · rw [← hu, dev_mid h8 h6]
            have := mid_uIcc (h := (f s₀).im) (H := H) h8 h6
            rw [uIcc_of_le h2.le] at this
            simpa using this
      intro s hs hd
      have hpc : IsPreconnected (Ici s₀') := isPreconnected_Ici
      have h4 : (Ici s₀' ∩ (A ∩ (closure A)ᶜ)).Nonempty := by
        have := hpc (g ⁻¹' downSet (dev f s₀ H)) (closure A)ᶜ (oD.preimage D'.proper.cont) isClosed_closure.isOpen_compl
          (fun u hu => by
            by_cases h : u ∈ closure A
            · exact Or.inl (hAcl u hu h).2
            · exact Or.inr h) ⟨s, hs, hd⟩ ⟨s₁, hs₁, fun h => Set.disjoint_left.1 hF.sides.2.2.1 hup (hAcl s₁ hs₁ h).2⟩
        obtain ⟨u, hu, hu1, hu2⟩ := this
        exact ⟨u, hu, ⟨hu, hu1⟩, hu2⟩
      obtain ⟨u, -, hu1, hu2⟩ := h4
      exact hu2 (subset_closure hu1)
  -- the segment is above the new line
  have ray : ∀ z : ℂ, z.re < 0 → H < z.im → z ∈ upSet (dev f s₀ H) := by
    intro z hz1 hz2
    refine hF.mem_upSet_of_ray fun t ht h => ?_
    rcases D.range_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨u, hu, h⟩
    · simp at h; linarith
    · simp at h; linarith
    · have a := congrArg Complex.re h
      simp at a
      have := D.pos u (D.s0.trans hu); linarith
  intro z hz
  rcases D'.range_iff.1 hz with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨s, hs, rfl⟩
  · exact (hcl (D.range_iff.2 (Or.inl ⟨h, h'⟩))).1
  · rw [uIcc_of_ge h3.le] at h'
    rcases h'.1.eq_or_lt with h5 | h5
    · exact (hcl (D.range_iff.2 (Or.inl ⟨h.le, h5.symm⟩))).1
    refine mem_closure_of_tendsto (f := fun n : ℕ => z - ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) (b := atTop) ?_
      (Eventually.of_forall fun n => ray _ ?_ ?_)
    · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.sub this
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; linarith
  · exact (mem_closure_upSet hF).2 (tail s hs)

end IGBlueprint.Lib.N79_1RulHld
