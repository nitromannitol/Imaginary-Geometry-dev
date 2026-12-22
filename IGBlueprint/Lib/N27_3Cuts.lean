import IGBlueprint.Lib.N27_3JointDefs

/-! Rational cuts for the launch in node 27.3: two fresh clear arms admit
rational earlier times which still miss the whole opposite piece, and the two
remaining closed pieces lie in one listed disk. -/

set_option autoImplicit false
noncomputable section
open Set Topology Filter

namespace IGBlueprint.Lib.N27_3
open IGBlueprint

theorem fresh_continuousAt {a : Passage} {s : ℝ} (h : a.fresh s) :
    ContinuousAt a.pos s := by
  obtain ⟨d, hd, -, hc, -, -⟩ := h.1
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem freshInterval_continuousOn {a : Passage} {l r : ℝ} (h : a.freshInterval l r) :
    ContinuousOn a.pos (Icc l r) := fun s hs =>
  (fresh_continuousAt (h.2.2 s hs)).continuousWithinAt

theorem freshInterval_injOn {a : Passage} {l r : ℝ} (h : a.freshInterval l r) :
    InjOn a.pos (Icc l r) := by
  have key : ∀ s₁ ∈ Icc l r, ∀ s₂ ∈ Icc l r, s₁ < s₂ → a.pos s₁ ≠ a.pos s₂ := by
    intro s₁ h₁ s₂ h₂ hlt he
    have hf := h.2.2 s₂ h₂
    refine hf.2.2 (Ioi s₁) (Ioi_mem_nhds hlt) (subset_closure ?_)
    exact ⟨s₁, ⟨⟨h.2.1 h₁, hlt.le⟩, fun hc => lt_irrefl s₁ hc⟩, he⟩
  intro s₁ h₁ s₂ h₂ he
  rcases lt_trichotomy s₁ s₂ with h' | h' | h'
  · exact absurd he (key s₁ h₁ s₂ h₂ h')
  · exact h'
  · exact absurd he.symm (key s₂ h₂ s₁ h₁ h')

/-- Just after its left end, the past of an arm still misses a compact set
which the past at the left end misses. -/
theorem eventually_earlier_disjoint {a : Passage} {l r : ℝ} {K : Set ℂ}
    (h : a.freshInterval l r) (hK : IsClosed K) (hd : Disjoint K (a.earlier l)) :
    ∀ᶠ u in 𝓝[>] l, Disjoint K (a.earlier u) := by
  have hl : l ∈ Icc l r := left_mem_Icc.2 h.1.le
  have hlK : a.pos l ∉ K := fun hc =>
    disjoint_left.1 hd hc (subset_closure ⟨l, ⟨h.2.1 hl, self_mem_Iic⟩, rfl⟩)
  have hn : ∀ᶠ t in 𝓝 l, a.pos t ∉ K :=
    (fresh_continuousAt (h.2.2 l hl)).preimage_mem_nhds (hK.isOpen_compl.mem_nhds hlK)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hn
  have hsmall : ∀ᶠ u in 𝓝[>] l, u ∈ Ioo l (min (l + ε) r) :=
    Ioo_mem_nhdsGT (lt_min (by linarith) h.1)
  filter_upwards [hsmall] with u hu
  have hur : u ≤ r := hu.2.le.trans (min_le_right _ _)
  have hsub : a.earlier u ⊆ a.earlier l ∪ a.pos '' Icc l u := by
    refine closure_minimal ?_ (isClosed_closure.union ?_)
    · rintro _ ⟨t, ⟨ht, htu⟩, rfl⟩
      rcases le_total t l with htl | htl
      · exact Or.inl (subset_closure ⟨t, ⟨ht, htl⟩, rfl⟩)
      · exact Or.inr ⟨t, ⟨htl, htu⟩, rfl⟩
    · exact (isCompact_Icc.image_of_continuousOn
        ((freshInterval_continuousOn h).mono (Icc_subset_Icc le_rfl hur))).isClosed
  refine disjoint_left.2 fun z hz hzu => ?_
  rcases hsub hzu with h1 | ⟨t, ht, rfl⟩
  · exact disjoint_left.1 hd hz h1
  · refine hb ?_ hz
    have h2 : u < l + ε := hu.2.trans_le (min_le_left _ _)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The rational cuts of the launch. -/
theorem rational_cuts {V : Window} {a b : Passage} {l r m n s t T : ℝ}
    (hp : ClearPair V a b l r m n) (hs : s ∈ Ioo l T) (hT : T < r) (ht : t ∈ Ioo m n)
    {d' : ℝ} (hd : d' ∈ Ioo l s) :
    ∃ u v : ℚ, (u : ℝ) ∈ Ioo l d' ∧ (v : ℝ) ∈ Ioo m t ∧
      Disjoint (a.pos '' Icc (u : ℝ) r) (b.earlier v) ∧
      Disjoint (b.pos '' Icc (v : ℝ) n) (a.earlier u) := by
  obtain ⟨ha, hb, hab, hba⟩ := hp
  have hlr : l < r := ha.1.1
  have hmn : m < n := hb.1.1
  have hA : IsClosed (a.pos '' Icc l r) :=
    (isCompact_Icc.image_of_continuousOn (freshInterval_continuousOn ha.1)).isClosed
  have hB : IsClosed (b.pos '' Icc m n) :=
    (isCompact_Icc.image_of_continuousOn (freshInterval_continuousOn hb.1)).isClosed
  have h1 : ∀ᶠ u in 𝓝[>] l, u ∈ Ioo l d' ∧ Disjoint (b.pos '' Icc m n) (a.earlier u) := by
    filter_upwards [Ioo_mem_nhdsGT hd.1, eventually_earlier_disjoint ha.1 hB hba] with u hu hu'
    exact ⟨hu, hu'⟩
  have h2 : ∀ᶠ v in 𝓝[>] m, v ∈ Ioo m t ∧ Disjoint (a.pos '' Icc l r) (b.earlier v) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1, eventually_earlier_disjoint hb.1 hA hab] with v hv hv'
    exact ⟨hv, hv'⟩
  obtain ⟨u₀, hu₀, hsub₁⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hd.1).1 h1
  obtain ⟨v₀, hv₀, hsub₂⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht.1).1 h2
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show l < u₀ from hu₀)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show m < v₀ from hv₀)
  have hu := hsub₁ ⟨hu1, hu2⟩
  have hv := hsub₂ ⟨hv1, hv2⟩
  exact ⟨u, v, hu.1, hv.1,
    hv.2.mono_left (image_mono (Icc_subset_Icc hu.1.1.le le_rfl)),
    hu.2.mono_left (image_mono (Icc_subset_Icc hv.1.1.le le_rfl))⟩

/-- The two remaining closed pieces meet, so one listed disk holds both. -/
theorem listed_disk_pieces {V : Window} {L : Set Window} (hL : DiskList V L)
    {a b : Passage} {l r m n s t : ℝ} (ha : ClearArm V a l r) (hb : ClearArm V b m n)
    {u v : ℝ} (hu : u ∈ Ioo l s) (hsr : s < r) (hv : v ∈ Ioo m t) (htn : t < n)
    (he : a.pos s = b.pos t) :
    ∃ U ∈ L, a.pos '' Icc u r ⊆ points U ∧ b.pos '' Icc v n ⊆ points U := by
  have hau : Icc u r ⊆ Icc l r := Icc_subset_Icc hu.1.le le_rfl
  have hbv : Icc v n ⊆ Icc m n := Icc_subset_Icc hv.1.le le_rfl
  have hac := (freshInterval_continuousOn ha.1).mono hau
  have hbc := (freshInterval_continuousOn hb.1).mono hbv
  have hsI : s ∈ Icc u r := ⟨hu.2.le, hsr.le⟩
  have htI : t ∈ Icc v n := ⟨hv.2.le, htn.le⟩
  have hcpt : IsCompact (a.pos '' Icc u r ∪ b.pos '' Icc v n) :=
    (isCompact_Icc.image_of_continuousOn hac).union (isCompact_Icc.image_of_continuousOn hbc)
  have hcon : IsConnected (a.pos '' Icc u r ∪ b.pos '' Icc v n) :=
    IsConnected.union ⟨a.pos s, mem_image_of_mem _ hsI, he ▸ mem_image_of_mem _ htI⟩
      ((isConnected_Icc (hu.2.trans hsr).le).image _ hac)
      ((isConnected_Icc (hv.2.trans htn).le).image _ hbc)
  have hsub : a.pos '' Icc u r ∪ b.pos '' Icc v n ⊆ points V :=
    union_subset ((image_mono hau).trans ha.2.1.image_subset)
      ((image_mono hbv).trans hb.2.1.image_subset)
  obtain ⟨U, hU, h⟩ := hL.2.2 _ hcpt hcon hsub
  exact ⟨U, hU, subset_union_left.trans h, subset_union_right.trans h⟩

/-- A fresh point is not in the closed past of an earlier time. -/
theorem fresh_notMem_earlier {a : Passage} {l r u x : ℝ} (h : a.freshInterval l r)
    (hx : x ∈ Icc l r) (hux : u < x) : a.pos x ∉ a.earlier u := by
  intro hc
  refine (h.2.2 x hx).2.2 (Ioi u) (Ioi_mem_nhds hux) (closure_mono (image_mono ?_) hc)
  intro y hy
  exact ⟨⟨hy.1, le_trans hy.2 hux.le⟩, fun hc' => not_lt.2 (show y ≤ u from hy.2) hc'⟩

/-- After both cuts the two half open pieces form one connected set off both
closed pasts, inside the listed disk. -/
theorem cut_pieces_connected {V U : Window} {a b : Passage} {l r m n s t u v : ℝ}
    (ha : ClearArm V a l r) (hb : ClearArm V b m n)
    (hu : u ∈ Ioo l s) (hsr : s < r) (hv : v ∈ Ioo m t) (htn : t < n)
    (he : a.pos s = b.pos t)
    (hab : Disjoint (a.pos '' Icc u r) (b.earlier v))
    (hba : Disjoint (b.pos '' Icc v n) (a.earlier u))
    (hA : a.pos '' Icc u r ⊆ points U) (hB : b.pos '' Icc v n ⊆ points U) :
    let S := a.pos '' Ioc u r ∪ b.pos '' Ioc v n
    IsConnected S ∧ S ⊆ points U \ (a.earlier u ∪ b.earlier v) := by
  have hau : Icc u r ⊆ Icc l r := Icc_subset_Icc hu.1.le le_rfl
  have hbv : Icc v n ⊆ Icc m n := Icc_subset_Icc hv.1.le le_rfl
  have hac := ((freshInterval_continuousOn ha.1).mono hau).mono Ioc_subset_Icc_self
  have hbc := ((freshInterval_continuousOn hb.1).mono hbv).mono Ioc_subset_Icc_self
  have hsI : s ∈ Ioc u r := ⟨hu.2, hsr.le⟩
  have htI : t ∈ Ioc v n := ⟨hv.2, htn.le⟩
  refine ⟨IsConnected.union ⟨a.pos s, mem_image_of_mem _ hsI, he ▸ mem_image_of_mem _ htI⟩
    ((isConnected_Ioc (hu.2.trans hsr)).image _ hac)
    ((isConnected_Ioc (hv.2.trans htn)).image _ hbc), ?_⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · have hx' : x ∈ Icc u r := Ioc_subset_Icc_self hx
    refine ⟨hA (mem_image_of_mem _ hx'), ?_⟩
    rintro (h | h)
    · exact fresh_notMem_earlier ha.1 (hau hx') hx.1 h
    · exact disjoint_left.1 hab (mem_image_of_mem _ hx') h
  · have hx' : x ∈ Icc v n := Ioc_subset_Icc_self hx
    refine ⟨hB (mem_image_of_mem _ hx'), ?_⟩
    rintro (h | h)
    · exact disjoint_left.1 hba (mem_image_of_mem _ hx') h
    · exact fresh_notMem_earlier hb.1 (hbv hx') hx.1 h

end IGBlueprint.Lib.N27_3
