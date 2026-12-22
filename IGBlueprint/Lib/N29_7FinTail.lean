import IGBlueprint.Lib.N29_7FinScale

/-! Facts on the order of the lines which follow from the partition into lenses alone: the first line
is below its translate, the open right walls are dense, and the middle line does not return behind
a lens. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_2

variable {f : ℝ → ℂ} {a b c : Passage}

/-- The exponential is injective on the gap only if the line is below its translate. -/
theorem below_of_inj (hf : ProperLine f) (hi : InjOn cexp (Gap f (deck 1 ∘ f))) : Below f (deck 1 ∘ f) := by
  have hg := N29_2.properLine_deck hf 1
  have hP : 0 < fullTurn := by unfold fullTurn; positivity
  -- a point off all translates which is above the line stays above after one turn
  have step : ∀ z, (∀ n : ℤ, z ∉ range (deck n ∘ f)) → z ∈ upSet f → deck 1 z ∈ upSet f := by
    intro z hoff hz
    by_contra hn
    have side : ∀ (n : ℤ) (w : ℂ), deck n w ∈ upSet f ↔ w ∈ upSet (deck (-n) ∘ f) := fun n w => by
      have := (side_deck hf (-n) n w).1
      rwa [neg_add_cancel, deck_zero_comp] at this
    have sideD : ∀ (n : ℤ) (w : ℂ), deck n w ∈ downSet f ↔ w ∈ downSet (deck (-n) ∘ f) := fun n w => by
      have := (side_deck hf (-n) n w).2
      rwa [neg_add_cancel, deck_zero_comp] at this
    have dich : ∀ n : ℤ, deck n z ∉ upSet f → deck n z ∈ downSet f := fun n h => by
      by_contra h'
      rw [side] at h
      rw [sideD] at h'
      exact hoff (-n) (mem_range_of_notMem (N29_2.properLine_deck hf (-n)) h h')
    obtain ⟨B, hB⟩ := hf.exists_im_bound z.re z.re
    obtain ⟨K, hK⟩ := exists_nat_ge ((B + |z.im|) / fullTurn)
    have hK' : B + |z.im| ≤ fullTurn * K := by rw [div_le_iff₀ hP] at hK; linarith
    obtain ⟨e1, e2⟩ := deck_extreme_sides hf (z := z) (K := K) fun t ht => by
      have := hB t (by rw [ht]; exact ⟨le_rfl, le_rfl⟩)
      have h3 := abs_sub (f t).im z.im
      linarith
    have hup : ∃ n : ℕ, deck ((n : ℤ) + 1) z ∈ upSet f :=
      ⟨K, by rw [side]; exact e1 _ (by push_cast; linarith)⟩
    have hdn : ∃ n : ℕ, deck (-(n : ℤ)) z ∈ downSet f :=
      ⟨K + 1, by rw [sideD]; exact e2 _ (by push_cast; linarith)⟩
    classical
    set N := Nat.find hup with hN
    have hN1 : deck ((N : ℤ) + 1) z ∈ upSet f := Nat.find_spec hup
    have hN0 : N ≠ 0 := by
      intro h; rw [h] at hN1; exact hn (by simpa using hN1)
    have hN2 : deck (N : ℤ) z ∈ downSet f := by
      refine dich _ fun h => ?_
      refine Nat.find_min hup (Nat.sub_lt (Nat.pos_of_ne_zero hN0) one_pos) ?_
      have : (((N - 1 : ℕ) : ℤ) + 1) = N := by omega
      rw [this]; exact h
    set M := Nat.find hdn with hM
    have hM1 : deck (-(M : ℤ)) z ∈ downSet f := Nat.find_spec hdn
    have hz0 : deck 0 z = z := by simp [deck]
    have hM0 : M ≠ 0 := by
      intro h; rw [h] at hM1
      simp only [Nat.cast_zero, neg_zero, hz0] at hM1
      exact Set.disjoint_left.1 (disj hf) hz hM1
    have hM2 : deck (1 + -(M : ℤ)) z ∈ upSet f := by
      by_contra h
      refine Nat.find_min hdn (Nat.sub_lt (Nat.pos_of_ne_zero hM0) one_pos) ?_
      have h1 := dich _ h
      have : -(((M - 1 : ℕ) : ℤ)) = 1 + -(M : ℤ) := by omega
      rw [this]; exact h1
    have shift : ∀ n : ℤ, deck n z ∈ downSet f → deck (1 + n) z ∈ downSet (deck 1 ∘ f) := fun n h => by
      have h1 := (side_deck hf 0 1 (deck n z)).2
      rw [zero_add, deck_zero_comp] at h1
      have h2 : deck 1 (deck n z) = deck (1 + n) z := by simp only [deck]; push_cast; ring
      rw [h2] at h1
      exact h1.2 h
    have g1 : deck (1 + (N : ℤ)) z ∈ Gap f (deck 1 ∘ f) := ⟨by rw [add_comm]; exact hN1, shift _ hN2⟩
    have g2 : deck (1 + -(M : ℤ)) z ∈ Gap f (deck 1 ∘ f) := ⟨hM2, shift _ hM1⟩
    have h1 := hi g1 g2 (by rw [N29_5Fin.exp_deck, N29_5Fin.exp_deck])
    have h2 : (((1 + (N : ℤ) : ℤ) : ℂ)) = ((1 + -(M : ℤ) : ℤ) : ℂ) := by
      simp only [deck] at h1
      have h3 := add_left_cancel h1
      have h4 := mul_right_cancel₀ Complex.I_ne_zero h3
      exact mul_left_cancel₀ (by exact_mod_cast hP.ne') h4
    have h3 : (1 + (N : ℤ) : ℤ) = 1 + -(M : ℤ) := by exact_mod_cast h2
    omega
  -- points off all translates are dense
  have hdense : Dense (⋂ n : ℤ, (range (deck n ∘ f))ᶜ) := by
    refine dense_iInter_of_isOpen (fun n => ?_) fun n => ?_
    · have h := (N29_2.properLine_deck hf n).sides'
      rw [← h.2.2.2.1]; exact h.1.union h.2.1
    · have h := (N29_2.properLine_deck hf n).sides'
      rw [← h.2.2.2.1]
      intro z
      by_cases hz : z ∈ range (deck n ∘ f)
      · exact closure_mono subset_union_left (h.2.2.2.2.2.2.2.2 hz).1
      · exact subset_closure (h.2.2.2.1 ▸ hz)
  refine below_of_up hf hg ?_
  rintro _ ⟨t, rfl⟩
  have h1 : f t ∈ closure (upSet f ∩ ⋂ n : ℤ, (range (deck n ∘ f))ᶜ) :=
    closure_minimal (hdense.open_subset_closure_inter hf.sides'.1) isClosed_closure
      (hf.sides'.2.2.2.2.2.2.2.2 ⟨t, rfl⟩).1
  have hc : Continuous (deck 1) := by unfold deck; fun_prop
  have h2 := hc.continuousOn.image_closure (s := upSet f ∩ ⋂ n : ℤ, (range (deck n ∘ f))ᶜ) (mem_image_of_mem _ h1)
  refine closure_mono ?_ h2
  rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
  exact step z (fun n => mem_iInter.1 hz2 n) hz1

section
variable (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos) (hac : Below a.pos c.pos)
include ha hc hac

/-- **The open right walls are dense away from the translate.** -/
theorem wall_dense {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hsc : a.pos (lt s) ∉ range c.pos) {V : Set ℝ} (hV : IsOpen V)
    (hsV : s ∈ V) : ∃ s' ∈ V, ∃ l : Lens, l.incident a c ∧ ∃ s₀ s₁ t₀ t₁, Cell a.pos c.pos s₀ s₁ t₀ t₁ ∧
      l.entry = pt (lineArc a.pos s₀) ∧ l.exit = pt (lineArc a.pos s₁) ∧
      l.room = pt '' InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) ∧ s' ∈ Ioo s₀ s₁ := by
  have hC : ProperLine c.pos := hc ▸ N29_2.properLine_deck ha 1
  have hsI := Ioo_subset_Icc_self hs
  set u := lineArc a.pos with hu
  have hus : u s = pk (a.pos (lt s)) := lineArc_mid hs
  have hucpt : IsCompact (u '' (Icc 0 1 \ V)) := (isCompact_Icc.diff hV).image_of_continuousOn
    ((lineArc_continuousOn ha).mono sdiff_subset)
  have hdc : a.pos (lt s) ∈ downSet c.pos := by
    by_contra h
    exact hsc (mem_range_of_notMem hC (hac.down ha _) h)
  have hO : IsOpen ((u '' (Icc 0 1 \ V))ᶜ ∩ pk '' downSet c.pos) :=
    hucpt.isClosed.isOpen_compl.inter (isOpenMap_pk _ hC.sides'.2.1)
  have hmem : u s ∈ (u '' (Icc 0 1 \ V))ᶜ ∩ pk '' downSet c.pos := by
    refine ⟨?_, hus ▸ mem_image_of_mem _ hdc⟩
    rintro ⟨x, hx, he⟩
    exact hx.2 (lineArc_injOn ha hx.1 hsI he ▸ hsV)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  have hcl : u s ∈ closure (pk '' upSet a.pos) := by
    rw [hus]
    exact image_closure_subset_closure_image continuous_pk
      (mem_image_of_mem _ (ha.sides'.2.2.2.2.2.2.2.2 ⟨_, rfl⟩).1)
  obtain ⟨_, ⟨z, hz, rfl⟩, hzb⟩ := Metric.mem_closure_iff.1 hcl ε hε
  set γ : ℝ → ℂ := fun r => pk z + r * (u s - pk z) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγb : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ ball (u s) ε := by
    intro r hr
    have h1 : γ r = (1 - r) • pk z + r • u s := by
      simp only [hγ, Complex.real_smul]; push_cast; ring
    rw [h1]
    refine (convex_ball _ _) ?_ (mem_ball_self hε) (by linarith [hr.2]) hr.1 (by ring)
    rw [mem_ball, dist_comm]; exact hzb
  have hucl : IsClosed (u '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn (lineArc_continuousOn ha)).isClosed
  set R : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (u '' Icc 0 1) with hR
  have hRc : IsCompact R := isCompact_Icc.inter_right (hucl.preimage hγc)
  have hR1 : (1 : ℝ) ∈ R := ⟨⟨zero_le_one, le_rfl⟩, by
    show γ 1 ∈ u '' Icc 0 1
    have : γ 1 = u s := by simp only [hγ]; push_cast; ring
    rw [this]; exact ⟨s, hsI, rfl⟩⟩
  have hr := hRc.sInf_mem ⟨1, hR1⟩
  set r := sInf R with hrdef
  have hsub : ∀ x ∈ Ico 0 r, γ x ∈ pk '' (upSet a.pos ∪ downSet a.pos) := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans hr.1.2⟩
    obtain ⟨w, hw, hwe⟩ := (hball (hγb x hxI)).2
    refine ⟨w, ?_, hwe⟩
    rw [ha.sides'.2.2.2.1]
    rintro ⟨t, rfl⟩
    obtain ⟨t', ht', rfl⟩ := N29_5Fin.exists_lt t
    refine not_lt.2 (csInf_le hRc.bddBelow ⟨hxI, ?_⟩) hx.2
    show γ x ∈ u '' Icc 0 1
    rw [← hwe]; exact ⟨t', Ioo_subset_Icc_self ht', lineArc_mid ht'⟩
  have hγ0 : γ 0 = pk z := by simp only [hγ]; push_cast; ring
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1.1 fun h => ?_
    have h1 : γ r ∈ u '' Icc 0 1 := hr.2
    rw [← h, hγ0] at h1
    obtain ⟨x, hx, he⟩ := h1
    have hx' := mem_Ioo_of_Diam hx (he ▸ pk_mem z)
    rw [hu, lineArc_mid hx'] at he
    exact (range_notMem_sides ha _).1 (pk_injective he ▸ hz)
  have hup : ∀ x ∈ Ico 0 r, γ x ∈ pk '' upSet a.pos := by
    have h1 : IsPreconnected (γ '' Ico 0 r) := isPreconnected_Ico.image _ hγc.continuousOn
    have h2 := h1.subset_left_of_subset_union (isOpenMap_pk _ ha.sides'.1) (isOpenMap_pk _ ha.sides'.2.1)
      ((disjoint_image_iff pk_injective).2 (disj ha)) (by
        rw [← image_union]; rintro _ ⟨x, hx, rfl⟩; exact hsub x hx)
      ⟨γ 0, mem_image_of_mem γ (show (0 : ℝ) ∈ Ico 0 r from ⟨le_rfl, hr0⟩), by
        rw [hγ0]; exact mem_image_of_mem _ hz⟩
    exact fun x hx => h2 (mem_image_of_mem _ hx)
  have hgap : ∀ x ∈ Ico 0 r, unpk (γ x) ∈ a.gapRegion c := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans hr.1.2⟩
    obtain ⟨w, hw, hwe⟩ := hup x hx
    obtain ⟨w', hw', hwe'⟩ := (hball (hγb x hxI)).2
    have : w' = w := pk_injective (hwe'.trans hwe.symm)
    subst this
    rw [← hwe, unpk_pk]
    exact ⟨hw, hw'⟩
  have hz0 : unpk (γ 0) = z := by rw [hγ0, unpk_pk]
  have hzg : z ∈ a.gapRegion c := hz0 ▸ hgap 0 ⟨le_rfl, hr0⟩
  obtain ⟨l, hl, hld⟩ := exists_incident ha hc hac hzg
  obtain ⟨s₀, s₁, t₀, t₁, h, hen, hex, hroom⟩ := cell_of_incident ha hc hac hl
  have hcomp : ∀ x ∈ Ico 0 r, unpk (γ x) ∈ points l.dom := by
    rw [hld]
    have h1 : IsPreconnected ((fun x => unpk (γ x)) '' Ico 0 r) := isPreconnected_Ico.image _
      (continuousOn_unpk.comp hγc.continuousOn fun x hx => image_subset_Diam _ (hup x hx))
    have h2 := h1.subset_connectedComponentIn (F := a.gapRegion c) (x := z) ⟨0, ⟨le_rfl, hr0⟩, hz0⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hgap x hx)
    exact fun x hx => h2 (mem_image_of_mem _ hx)
  have hin : ∀ x ∈ Ico 0 r, γ x ∈ InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
    intro x hx
    have h1 : pt (γ x) ∈ l.room := ⟨_, hcomp x hx, by
      rw [packed_eq, pk_unpk (image_subset_Diam _ (hup x hx))]⟩
    rw [hroom] at h1
    obtain ⟨w, hw, he⟩ := h1
    exact OnePoint.coe_injective he ▸ hw
  have hrcl : γ r ∈ closure (InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    have h1 : r ∈ closure (Ico 0 r) := by rw [closure_Ico hr0.ne]; exact ⟨hr0.le, le_rfl⟩
    exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hin x hx)
      (image_closure_subset_closure_image hγc (mem_image_of_mem _ h1))
  obtain ⟨s', hs', he⟩ := hr.2
  have he : u s' = γ r := he
  have hb := hball (hγb r hr.1)
  rw [← he] at hrcl hb
  have hsV' : s' ∈ V := by
    by_contra h
    exact hb.1 ⟨s', ⟨hs', h⟩, rfl⟩
  have hti := h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl hs' hrcl
  have hnc : ∀ t ∈ Icc (0 : ℝ) 1, u s' ≠ lineArc c.pos t := by
    intro t ht he
    obtain ⟨w, hw, hwe⟩ := hb.2
    have h1 := mem_Ioo_of_Diam ht (he ▸ hwe ▸ pk_mem w)
    rw [he, lineArc_mid h1] at hwe
    exact (range_notMem_sides hC _).2 (pk_injective hwe ▸ hw)
  refine ⟨s', hsV', l, hl, s₀, s₁, t₀, t₁, h, hen, hex, hroom, lt_of_le_of_ne hti.1 fun h1 => ?_,
    lt_of_le_of_ne hti.2 fun h1 => ?_⟩
  · exact hnc t₀ h.t0I (h1 ▸ h.opening)
  · exact hnc t₁ h.t1I (h1 ▸ h.closing)

omit ha hc hac in
/-- The times at which the middle line runs through the closed room of a lens. -/
theorem middle_times (hb : ProperLine b.pos) (hP : logPartition a b c) {l : Lens} (hl : l.incident a c)
    {s₀ s₁ : ℝ} (hen : l.entry = pt (lineArc a.pos s₀)) (hex : l.exit = pt (lineArc a.pos s₁))
    (h01 : l.entry ≠ l.exit) :
    ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ t₁ ∈ Icc (0 : ℝ) 1, t₀ < t₁ ∧ lineArc b.pos t₀ = lineArc a.pos s₀ ∧
      lineArc b.pos t₁ = lineArc a.pos s₁ ∧ l.entry = pt (lineArc b.pos t₀) ∧ l.exit = pt (lineArc b.pos t₁) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, pt (lineArc b.pos t) ∈ closure l.room → t ∈ Icc t₀ t₁ := by
  have hcr := hP.2.2.2.2.2.1 l hl
  obtain ⟨t₀, ht₀, e₀⟩ := packed_point hb hcr.1.1
  obtain ⟨t₁, ht₁, e₁⟩ := packed_point hb hcr.1.2.1
  have hle : t₀ ≤ t₁ := by have := hcr.1; rw [e₀, e₁] at this; exact (precedes_iff hb ht₀ ht₁).1 this
  have hlt : t₀ < t₁ := lt_of_le_of_ne hle fun h => h01 (by rw [e₀, e₁, h])
  refine ⟨t₀, ht₀, t₁, ht₁, hlt, OnePoint.coe_injective (e₀.symm.trans hen),
    OnePoint.coe_injective (e₁.symm.trans hex), e₀, e₁, fun t ht htr => ?_⟩
  have h1 := hcr.2.1
  rw [e₀, e₁, (between_eq hb ht₀ ht₁ hlt).1, packed_trace hb] at h1
  have h2 : pt (lineArc b.pos t) ∈ pt '' (lineArc b.pos '' Icc t₀ t₁) := by
    rw [h1]; exact ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, htr⟩
  obtain ⟨_, ⟨t', ht', rfl⟩, he⟩ := h2
  have := lineArc_injOn hb ⟨ht₀.1.trans ht'.1, ht'.2.trans ht₁.2⟩ ht (OnePoint.coe_injective he)
  exact this ▸ ht'

/-- **The middle line does not come back**: behind the exit of a lens the first line meets no point of
the middle line before its entrance. -/
theorem no_return (hb : ProperLine b.pos) (hP : logPartition a b c)
    (hns : ∀ x y : ℝ, x < y → ¬ a.pos '' Icc x y ⊆ range c.pos) {l : Lens} (hl : l.incident a c)
    {s₀ s₁ t₀ t₁ : ℝ} (h : ∃ t₀' t₁', Cell a.pos c.pos s₀ s₁ t₀' t₁')
    (hex : l.exit = pt (lineArc a.pos s₁))
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht : t₀ < t₁)
    (e₁ : lineArc b.pos t₁ = lineArc a.pos s₁) {s t : ℝ} (hs : s ∈ Icc s₁ 1) (htt : t ∈ Icc 0 t₀) :
    lineArc a.pos s ≠ lineArc b.pos t := by
  intro he
  obtain ⟨t₀', t₁', hcell⟩ := h
  have hC : ProperLine c.pos := hc ▸ N29_2.properLine_deck ha 1
  have httI : t ∈ Icc (0 : ℝ) 1 := ⟨htt.1, htt.2.trans ht₀.2⟩
  have htlt : t < t₁ := htt.2.trans_lt ht
  -- a lens whose open right wall contains a later time is passed later by the middle line
  have later : ∀ x : ℝ, s₁ ≤ x → ∀ j : Lens, j.incident a c → ∀ x₀ x₁ y₀ y₁, Cell a.pos c.pos x₀ x₁ y₀ y₁ →
      j.entry = pt (lineArc a.pos x₀) → j.exit = pt (lineArc a.pos x₁) →
      j.room = pt '' InteractingSLE.WangWu.jordanIn (loop a.pos c.pos x₀ x₁ y₀ y₁) → x ∈ Ioo x₀ x₁ →
      ∃ q₀ ∈ Icc (0 : ℝ) 1, ∃ q₁ ∈ Icc (0 : ℝ) 1, t₁ ≤ q₀ ∧ q₀ < q₁ ∧
        lineArc b.pos q₁ = lineArc a.pos x₁ ∧ ∀ q ∈ Icc (0 : ℝ) 1, lineArc b.pos q = lineArc a.pos x → q₀ ≤ q := by
    intro x hx j hj x₀ x₁ y₀ y₁ hcj hen' hex' hroom hxm
    obtain ⟨q₀, hq₀, q₁, hq₁, hq, a1, a2, a3, -, a5⟩ := middle_times hb hP hj hen' hex' (entry_ne_exit hj.1)
    have h1 : s₁ ≤ x₀ := by
      by_contra hn
      push Not at hn
      exact hcj.free s₁ ⟨hn, hx.trans_lt hxm.2⟩ t₁' hcell.t1I hcell.closing
    have h2 := (hP.2.2.2.2.2.2 l j hl hj (by
      rw [hex, hen']; exact (precedes_iff ha hcell.s1I hcj.s0I).2 h1)).2
    rw [hex, ← e₁, a3] at h2
    refine ⟨q₀, hq₀, q₁, hq₁, (precedes_iff hb ht₁ hq₀).1 h2, hq, a2, fun q hq' he' => (a5 q hq' ?_).1⟩
    rw [he', hroom]
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _
      (hcj.loop_closure ha hC (Or.inl ⟨x, Ioo_subset_Icc_self hxm, rfl⟩)))
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hcell.s1I.1.trans hs.1, hs.2⟩
  -- the time is not on an open right wall
  have notwall : ∀ j : Lens, j.incident a c → ∀ x₀ x₁ y₀ y₁, Cell a.pos c.pos x₀ x₁ y₀ y₁ →
      j.entry = pt (lineArc a.pos x₀) → j.exit = pt (lineArc a.pos x₁) →
      j.room = pt '' InteractingSLE.WangWu.jordanIn (loop a.pos c.pos x₀ x₁ y₀ y₁) → s ∉ Ioo x₀ x₁ := by
    intro j hj x₀ x₁ y₀ y₁ hcj hen' hex' hroom hxm
    obtain ⟨q₀, -, q₁, -, h1, -, -, h2⟩ := later s hs.1 j hj x₀ x₁ y₀ y₁ hcj hen' hex' hroom hxm
    have := h2 t httI he.symm
    linarith
  have hs1 : s₁ < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    rw [← h, ← e₁] at he
    exact htlt.ne (lineArc_injOn hb ht₁ httI he).symm
  -- the end points of the lenses before the time
  have hcl : lineArc b.pos t ∈ closure (lineArc b.pos '' Icc t₁ 1) := by
    rw [← he, Metric.mem_closure_iff]
    intro ε hε
    have hcont := lineArc_continuousOn ha s hsI
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 hcont ε hε
    set x := max s₁ (s - δ) with hx
    have hxs : x < s := max_lt hs1 (by linarith)
    have hx0 : 0 ≤ x := (hcell.s0.trans hcell.slt.le).trans (le_max_left _ _)
    -- a time off the translate
    obtain ⟨m₁, hm₁, m₂, hm₂, hm⟩ : ∃ m₁ ∈ Ioo x s, ∃ m₂ ∈ Ioo x s, m₁ < m₂ :=
      ⟨x + (s - x) / 3, ⟨by linarith, by linarith⟩, x + (s - x) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
    have hmI : ∀ {m}, m ∈ Ioo x s → m ∈ Ioo (0 : ℝ) 1 := fun hm => ⟨hx0.trans_lt hm.1, hm.2.trans_le hs.2⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hyc⟩ := not_subset.1 (hns _ _ (lt_strictMono (hmI hm₁) (hmI hm₂) hm))
    obtain ⟨y', hy', rfl⟩ := N29_5Fin.exists_lt y
    have hyx : y' ∈ Ioo x s := ⟨hm₁.1.trans_le ((lt_strictMono.le_iff_le (hmI hm₁) hy').1 hy.1),
      ((lt_strictMono.le_iff_le hy' (hmI hm₂)).1 hy.2).trans_lt hm₂.2⟩
    obtain ⟨z, hz, j, hj, x₀, x₁, y₀, y₁, hcj, hen', hex', hroom, hzm⟩ := wall_dense ha hc hac hy' hyc isOpen_Ioo hyx
    obtain ⟨q₀, hq₀, q₁, hq₁, h1, h2, h3, -⟩ := later z ((le_max_left _ _).trans hz.1.le) j hj x₀ x₁ y₀ y₁ hcj hen' hex' hroom hzm
    have hx1 : x₁ ≤ s := by
      by_contra hn
      push Not at hn
      exact notwall j hj x₀ x₁ y₀ y₁ hcj hen' hex' hroom ⟨hzm.1.trans hz.2, hn⟩
    refine ⟨lineArc b.pos q₁, ⟨q₁, ⟨h1.trans h2.le, hq₁.2⟩, rfl⟩, ?_⟩
    rw [h3, dist_comm]
    refine hd hcj.s1I ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    have := (le_max_right s₁ (s - δ)).trans_lt (hz.1.trans hzm.2)
    linarith
  have hK : IsClosed (lineArc b.pos '' Icc t₁ 1) := (isCompact_Icc.image_of_continuousOn
    ((lineArc_continuousOn hb).mono (Icc_subset_Icc ht₁.1 le_rfl))).isClosed
  rw [hK.closure_eq] at hcl
  obtain ⟨q, hq, he'⟩ := hcl
  have := lineArc_injOn hb ⟨ht₁.1.trans hq.1, hq.2⟩ httI he'
  linarith [hq.1]

/-- **The two lines turn alike around the exit of a lens until its entrance.** -/
theorem turn_entry (hb : ProperLine b.pos) (hP : logPartition a b c)
    (hns : ∀ x y : ℝ, x < y → ¬ a.pos '' Icc x y ⊆ range c.pos) {l : Lens} (hl : l.incident a c)
    {s₀ s₁ t₀ t₁ : ℝ} (h : ∃ t₀' t₁', Cell a.pos c.pos s₀ s₁ t₀' t₁')
    (hex : l.exit = pt (lineArc a.pos s₁))
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht : t₀ < t₁)
    (e₀ : lineArc b.pos t₀ = lineArc a.pos s₀) (e₁ : lineArc b.pos t₁ = lineArc a.pos s₁) :
    turn (lineArc a.pos) 0 s₀ (lineArc a.pos s₁) = turn (lineArc b.pos) 0 t₀ (lineArc a.pos s₁) := by
  have hret := fun {s t : ℝ} => no_return ha hc hac hb hP hns hl h hex ht₀ ht₁ ht e₁ (s := s) (t := t)
  obtain ⟨t₀', t₁', hcell⟩ := h
  have hs1I := hcell.s1I
  set S : Set ℂ := lineArc a.pos '' Icc s₁ 1 ∪ (fun r : ℝ => (r : ℂ)) '' Ici 1 with hS
  have hSc : IsPreconnected S := by
    refine IsPreconnected.union (1 : ℂ) ⟨1, ⟨hs1I.2, le_rfl⟩, lineArc_one⟩ ⟨1, mem_Ici.2 le_rfl, by simp⟩
      (isPreconnected_Icc.image _ ((lineArc_continuousOn ha).mono (Icc_subset_Icc hs1I.1 le_rfl)))
      (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn)
  have hSb : ¬ Bornology.IsBounded S := by
    intro hB
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hB
    have := hR ((max 1 (R + 1) : ℝ) : ℂ) (Or.inr ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    linarith [le_max_right 1 (R + 1)]
  have hray : ∀ {k : ℝ → ℂ} {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x ≠ 1 → lineArc k x ∉ (fun r : ℝ => (r : ℂ)) '' Ici 1 := by
    rintro k x hx hx1 ⟨r, hr, he⟩
    have hr : 1 ≤ r := hr
    rcases Icc_cases hx with rfl | rfl | h'
    · rw [lineArc_zero] at he
      have := congrArg Complex.re he
      simp at this; linarith
    · exact hx1 rfl
    · have h1 : lineArc k x ∈ Diam := lineArc_mem h'
      rw [← he] at h1
      have h2 : |r| + |(0 : ℝ)| < 1 := by simpa [Diam] using h1
      rw [abs_zero, add_zero, abs_of_pos (by linarith)] at h2
      linarith
  refine turn_eq_of_unbounded hcell.s0 ht₀.1 ((lineArc_continuousOn ha).mono (Icc_subset_Icc le_rfl hcell.s0I.2))
    ((lineArc_continuousOn hb).mono (Icc_subset_Icc le_rfl ht₀.2)) (by rw [lineArc_zero, lineArc_zero]) e₀.symm hSc
    ?_ ?_ hSb (Or.inl ⟨s₁, ⟨le_rfl, hs1I.2⟩, rfl⟩)
  · rintro x hx (⟨y, hy, he⟩ | hr)
    · have := lineArc_injOn ha ⟨hs1I.1.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans hcell.s0I.2⟩ he
      linarith [hy.1, hx.2, hcell.slt]
    · exact hray ⟨hx.1, hx.2.trans hcell.s0I.2⟩ (by linarith [hx.2, hcell.slt, hcell.s1]) hr
  · rintro x hx (⟨y, hy, he⟩ | hr)
    · exact hret hy hx he
    · exact hray ⟨hx.1, hx.2.trans ht₀.2⟩ (by linarith [hx.2, ht₁.2]) hr

end

end IGBlueprint.Lib.N29_7Fin
