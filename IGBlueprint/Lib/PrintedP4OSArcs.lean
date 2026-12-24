import IGBlueprint.Lib.PrintedP4OSRays

/-!
# Finitely many arcs covering a path

A path which is locally an arc is covered, up to any time, by finitely many arcs read on it, when its limit at the
start is not on it and either it is simple near the start or its early part misses the set to be covered.  The same
holds after any time for a path which has a limit at the end and is simple near it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.OneSidedRays

open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N30_1Fin (ArcOf)

/-- The part `S` of the path `x` covers `K` by finitely many arcs, read at interior times of `S`. -/
def ArcCover (x : ℝ → ℂ) (S : Set ℝ) (K : Set ℂ) : Prop :=
  ∃ 𝒜 : Set ((ℝ → ℂ) × (ℝ → ℝ)), 𝒜.Finite ∧
    (∀ p ∈ 𝒜, ArcOf p.1 x p.2 ∧ MapsTo p.2 (Ioo 0 1) (interior S) ∧ p.1 '' Icc 0 1 ⊆ closure (x '' S)) ∧
    K ⊆ ⋃ p ∈ 𝒜, p.1 '' Icc 0 1

variable {x : ℝ → ℂ} {S T : Set ℝ} {K L : Set ℂ}

lemma ArcCover.union (h : ArcCover x S K) (h' : ArcCover x T L) : ArcCover x (S ∪ T) (K ∪ L) := by
  obtain ⟨𝒜, hf, h1, h2⟩ := h
  obtain ⟨ℬ, hf', h1', h2'⟩ := h'
  refine ⟨𝒜 ∪ ℬ, hf.union hf', fun p hp => ?_, ?_⟩
  · rcases hp with hp | hp
    · obtain ⟨a, b, c⟩ := h1 p hp
      exact ⟨a, b.mono_right (interior_mono subset_union_left),
        c.trans (closure_mono (image_mono subset_union_left))⟩
    · obtain ⟨a, b, c⟩ := h1' p hp
      exact ⟨a, b.mono_right (interior_mono subset_union_right),
        c.trans (closure_mono (image_mono subset_union_right))⟩
  · rw [biUnion_union]
    exact union_subset_union h2 h2'

lemma ArcCover.mono (h : ArcCover x S K) (hS : S ⊆ T) (hK : L ⊆ K) : ArcCover x T L := by
  obtain ⟨𝒜, hf, h1, h2⟩ := h
  refine ⟨𝒜, hf, fun p hp => ?_, hK.trans h2⟩
  obtain ⟨a, b, c⟩ := h1 p hp
  exact ⟨a, b.mono_right (interior_mono hS), c.trans (closure_mono (image_mono hS))⟩

/-- A compact time interval. -/
lemma cover_Icc (hx : Continuous x) (hloc : ∀ s, LocArc x s) {a b : ℝ} (hab : a < b) :
    ArcCover x (Icc a b) (x '' Icc a b) := by
  obtain ⟨n, u, hu, hcov⟩ := exists_simple_cut hloc hab
  refine ⟨range fun i => (seg x (u i).1 (u i).2, fun r => (u i).1 + ((u i).2 - (u i).1) * r),
    finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu i
    refine ⟨arcOf_seg hx h1 h4, fun r hr => ?_, ?_⟩
    · rw [interior_Icc]
      have h5 := mul_pos (sub_pos.2 h1) hr.1
      have h6 := mul_lt_mul_of_pos_left hr.2 (sub_pos.2 h1)
      exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [seg_image h1]
      exact (image_mono (Icc_subset_Icc h2 h3)).trans subset_closure
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ht)
    refine mem_biUnion (mem_range_self i) ?_
    show x t ∈ seg x (u i).1 (u i).2 '' Icc 0 1
    rw [seg_image (hu i).1]
    exact ⟨t, hi, rfl⟩

/-- An arc from a path read on a clock which has limits at both ends. -/
lemma arcOf_of_limits {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 1)) (hm : StrictMonoOn g (Ioo 0 1))
    (hx : Continuous x) {c0 c1 : ℂ} (h0 : Tendsto (x ∘ g) (𝓝[>] 0) (𝓝 c0))
    (h1 : Tendsto (x ∘ g) (𝓝[<] 1) (𝓝 c1)) (hi : InjOn x (g '' Ioo 0 1)) (h01 : c0 ≠ c1)
    (hn0 : c0 ∉ x '' (g '' Ioo 0 1)) (hn1 : c1 ∉ x '' (g '' Ioo 0 1)) :
    ∃ w, ArcOf w x g ∧ w '' Icc 0 1 = insert c0 (insert c1 (x '' (g '' Ioo 0 1))) := by
  have hc : ContinuousOn (x ∘ g) (Ioo 0 1) := hx.comp_continuousOn hg
  set f := extendFrom (Ioo (0 : ℝ) 1) (x ∘ g) with hf
  set cl : ℝ → ℝ := fun t => max 0 (min t 1) with hcl
  have hfc : ContinuousOn f (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hc h0 h1
  have hf0 : f 0 = c0 := eq_lim_at_left_extendFrom_Ioo zero_lt_one h0
  have hf1 : f 1 = c1 := eq_lim_at_right_extendFrom_Ioo zero_lt_one h1
  have hfr : ∀ r ∈ Ioo (0 : ℝ) 1, f r = x (g r) := fun r hr => extendFrom_extends hc r hr
  have hclm : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcli : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ht => by
    show max 0 (min t 1) = t
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, f (cl t) = f t := fun t ht => by rw [hcli t ht]
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, (t = 0 ∧ f t = c0) ∨ (t = 1 ∧ f t = c1) ∨
      (t ∈ Ioo (0 : ℝ) 1 ∧ f t = x (g t)) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl ⟨h.symm, h ▸ hf0⟩
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl ⟨h', h' ▸ hf1⟩)
    exact Or.inr (Or.inr ⟨⟨h, h'⟩, hfr t ⟨h, h'⟩⟩)
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, x (g t) ∈ x '' (g '' Ioo 0 1) := fun t ht =>
    mem_image_of_mem _ (mem_image_of_mem _ ht)
  refine ⟨fun t => f (cl t), ⟨?_, ?_, ?_, ?_, hg, hm, ?_⟩, ?_⟩
  · exact hfc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclm
  · intro s hs t ht he
    change f (cl s) = f (cl t) at he
    rw [hw s hs, hw t ht] at he
    rcases hval s hs with ⟨e1, v1⟩ | ⟨e1, v1⟩ | ⟨e1, v1⟩ <;>
      rcases hval t ht with ⟨e2, v2⟩ | ⟨e2, v2⟩ | ⟨e2, v2⟩ <;> rw [v1, v2] at he
    · rw [e1, e2]
    · exact absurd he h01
    · exact absurd (he ▸ hmem t e2) hn0
    · exact absurd he.symm h01
    · rw [e1, e2]
    · exact absurd (he ▸ hmem t e2) hn1
    · exact absurd (he ▸ hmem s e1) hn0
    · exact absurd (he ▸ hmem s e1) hn1
    · exact hm.injOn e1 e2 (hi (mem_image_of_mem _ e1) (mem_image_of_mem _ e2) he)
  · intro t ht
    show f (cl t) = f (cl 0)
    have h2 : cl t = 0 := by
      show max 0 (min t 1) = 0
      rw [min_eq_left (ht.le.trans zero_le_one), max_eq_left ht.le]
    rw [h2, hcli 0 (left_mem_Icc.2 zero_le_one)]
  · intro t ht
    show f (cl t) = f (cl 1)
    have h2 : cl t = 1 := by
      show max 0 (min t 1) = 1
      rw [min_eq_right ht.le, max_eq_right zero_le_one]
    rw [h2, hcli 1 (right_mem_Icc.2 zero_le_one)]
  · intro r hr
    show f (cl r) = x (g r)
    rw [hw r (Ioo_subset_Icc_self hr), hfr r hr]
  · ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      show f (cl t) ∈ _
      rw [hw t ht]
      rcases hval t ht with ⟨-, v⟩ | ⟨-, v⟩ | ⟨e, v⟩ <;> rw [v]
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_insert _ _)
      · exact mem_insert_of_mem _ (mem_insert_of_mem _ (hmem t e))
    · rintro (rfl | rfl | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
      · exact ⟨0, left_mem_Icc.2 zero_le_one, (hw 0 (left_mem_Icc.2 zero_le_one)).trans hf0⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, (hw 1 (right_mem_Icc.2 zero_le_one)).trans hf1⟩
      · exact ⟨r, Ioo_subset_Icc_self hr, (hw r (Ioo_subset_Icc_self hr)).trans (hfr r hr)⟩

/-- A path on a ray of times `t ≤ s` with a limit at the start is closed up by that limit. -/
lemma closure_Iic (hx : Continuous x) {c0 : ℂ} (h0 : Tendsto x atBot (𝓝 c0)) (s : ℝ) :
    closure (x '' Iic s) ⊆ insert c0 (x '' Iic s) := by
  intro p hp
  rcases eq_or_ne p c0 with h | h
  · exact Or.inl h
  refine Or.inr ?_
  obtain ⟨U, V, hU, hV, hpU, hcV, hUV⟩ := t2_separation h
  obtain ⟨M, hM⟩ := eventually_atBot.1 (h0.eventually (hV.mem_nhds hcV))
  have h1 : p ∈ closure (x '' Icc M s) := by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨_, ⟨hqO, hqU⟩, t, ht, rfl⟩ := mem_closure_iff_nhds.1 hp _ (inter_mem hO (hU.mem_nhds hpU))
    refine ⟨x t, hqO, t, ⟨?_, ht⟩, rfl⟩
    by_contra hlt
    exact hUV.le_bot ⟨hqU, hM t (not_le.1 hlt).le⟩
  rw [(isCompact_Icc.image hx).isClosed.closure_eq] at h1
  exact image_mono Icc_subset_Iic_self h1

lemma closure_Ici (hx : Continuous x) {c1 : ℂ} (h1 : Tendsto x atTop (𝓝 c1)) (s : ℝ) :
    closure (x '' Ici s) ⊆ insert c1 (x '' Ici s) := by
  have h2 := closure_Iic (x := fun t => x (-t)) (hx.comp continuous_neg)
    (h1.comp tendsto_neg_atBot_atTop) (-s)
  have h3 : (fun t => x (-t)) '' Iic (-s) = x '' Ici s := by
    rw [← image_image x Neg.neg, image_neg_Iic, neg_neg]
  rwa [h3] at h2

/-- The start of a path which is simple there. -/
lemma cover_start (hx : Continuous x) {c0 : ℂ} (h0 : Tendsto x atBot (𝓝 c0)) (hc0 : c0 ∉ range x) {s : ℝ}
    (hi : InjOn x (Iic s)) : ArcCover x (Iic s) (closure (x '' Iic s)) := by
  set g : ℝ → ℝ := fun r => s + 1 - r⁻¹ with hg
  have hgc : ContinuousOn g (Ioo 0 1) :=
    continuousOn_const.sub (continuousOn_inv₀.mono fun r hr => hr.1.ne')
  have hgm : StrictMonoOn g (Ioo 0 1) := fun a ha b _ hab => by
    have := inv_strictAnti₀ ha.1 hab
    show s + 1 - a⁻¹ < s + 1 - b⁻¹
    linarith
  have himg : g '' Ioo 0 1 = Iio s := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have := (one_lt_inv₀ hr.1).2 hr.2
      show s + 1 - r⁻¹ < s
      linarith
    · intro ht
      have h2 : 1 < s + 1 - t := by have := mem_Iio.1 ht; linarith
      refine ⟨(s + 1 - t)⁻¹, ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ h2⟩, ?_⟩
      show s + 1 - (s + 1 - t)⁻¹⁻¹ = t
      rw [inv_inv]
      ring
  have hbot : Tendsto g (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
  have hend : Tendsto g (𝓝[<] 1) (𝓝 s) := by
    have h2 : ContinuousAt g 1 := continuousAt_const.sub (continuousAt_inv₀ one_ne_zero)
    have h3 : g 1 = s := by
      show s + 1 - (1 : ℝ)⁻¹ = s
      rw [inv_one]
      ring
    exact h3 ▸ h2.tendsto.mono_left nhdsWithin_le_nhds
  have h01 : c0 ≠ x s := fun e => hc0 ⟨s, e.symm⟩
  have hn1 : x s ∉ x '' Iio s := fun ⟨t, ht, e⟩ =>
    (mem_Iio.1 ht).ne (hi (mem_Iio.1 ht).le self_mem_Iic e)
  obtain ⟨w, hw, him⟩ := arcOf_of_limits hgc hgm hx (h0.comp hbot) ((hx.tendsto s).comp hend)
    (himg ▸ hi.mono Iio_subset_Iic_self) h01 (fun ⟨t, _, e⟩ => hc0 ⟨t, e⟩) (himg ▸ hn1)
  have him' : w '' Icc 0 1 = insert c0 (x '' Iic s) := by
    rw [him, himg, ← image_insert_eq, Iio_insert]
  have hsub : insert c0 (x '' Iic s) ⊆ closure (x '' Iic s) :=
    insert_subset (mem_closure_of_tendsto h0 (Filter.eventually_of_mem (Iic_mem_atBot s)
      fun t ht => mem_image_of_mem x ht)) subset_closure
  refine ⟨{(w, g)}, finite_singleton _, ?_, ?_⟩
  · rintro _ rfl
    refine ⟨hw, fun r hr => ?_, him' ▸ hsub⟩
    rw [interior_Iic, ← himg]
    exact mem_image_of_mem g hr
  · rw [biUnion_singleton, him']
    exact closure_Iic hx h0 s

/-- The end of a path which is simple there. -/
lemma cover_end (hx : Continuous x) {c1 : ℂ} (h1 : Tendsto x atTop (𝓝 c1)) {s : ℝ}
    (hi : InjOn x (Ici s)) (hc1 : c1 ∉ x '' Ici s) : ArcCover x (Ici s) (closure (x '' Ici s)) := by
  set g : ℝ → ℝ := fun r => s - 1 + (1 - r)⁻¹ with hg
  have hgc : ContinuousOn g (Ioo 0 1) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).inv₀ fun r hr => (sub_pos.2 hr.2).ne')
  have hgm : StrictMonoOn g (Ioo 0 1) := fun a _ b hb hab => by
    have := inv_strictAnti₀ (sub_pos.2 hb.2) (sub_lt_sub_left hab 1)
    show s - 1 + (1 - a)⁻¹ < s - 1 + (1 - b)⁻¹
    linarith
  have himg : g '' Ioo 0 1 = Ioi s := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have := (one_lt_inv₀ (sub_pos.2 hr.2)).2 (by linarith [hr.1])
      show s < s - 1 + (1 - r)⁻¹
      linarith
    · intro ht
      have h2 : 1 < t - s + 1 := by have := mem_Ioi.1 ht; linarith
      have h3 := inv_pos.2 (zero_lt_one.trans h2)
      have h4 := inv_lt_one_of_one_lt₀ h2
      refine ⟨1 - (t - s + 1)⁻¹, ⟨by linarith, by linarith⟩, ?_⟩
      show s - 1 + (1 - (1 - (t - s + 1)⁻¹))⁻¹ = t
      rw [sub_sub_cancel, inv_inv]
      ring
  have htop : Tendsto g (𝓝[<] 1) atTop := by
    refine tendsto_atTop_add_const_left _ _ (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin
      fun r hr => sub_pos.2 (mem_Iio.1 hr)⟩
    have h2 : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hstart : Tendsto g (𝓝[>] 0) (𝓝 s) := by
    have h2 : ContinuousAt g 0 := continuousAt_const.add
      ((continuousAt_const.sub continuousAt_id).inv₀ (by simp))
    have h3 : g 0 = s := by
      show s - 1 + (1 - 0 : ℝ)⁻¹ = s
      rw [sub_zero, inv_one]
      ring
    exact h3 ▸ h2.tendsto.mono_left nhdsWithin_le_nhds
  have h01 : x s ≠ c1 := fun e => hc1 ⟨s, self_mem_Ici, e⟩
  have hn0 : x s ∉ x '' Ioi s := fun ⟨t, ht, e⟩ =>
    (mem_Ioi.1 ht).ne' (hi (mem_Ioi.1 ht).le self_mem_Ici e)
  obtain ⟨w, hw, him⟩ := arcOf_of_limits hgc hgm hx ((hx.tendsto s).comp hstart) (h1.comp htop)
    (himg ▸ hi.mono Ioi_subset_Ici_self) h01 (himg ▸ hn0)
    (himg ▸ fun h => hc1 (image_mono Ioi_subset_Ici_self h))
  have him' : w '' Icc 0 1 = insert c1 (x '' Ici s) := by
    rw [him, himg, insert_comm, ← image_insert_eq, Ioi_insert]
  have hsub : insert c1 (x '' Ici s) ⊆ closure (x '' Ici s) :=
    insert_subset (mem_closure_of_tendsto h1 (Filter.eventually_of_mem (Ici_mem_atTop s)
      fun t ht => mem_image_of_mem x ht)) subset_closure
  refine ⟨{(w, g)}, finite_singleton _, ?_, ?_⟩
  · rintro _ rfl
    refine ⟨hw, fun r hr => ?_, him' ▸ hsub⟩
    rw [interior_Ici, ← himg]
    exact mem_image_of_mem g hr
  · rw [biUnion_singleton, him']
    exact closure_Ici hx h1 s

/-- **The part up to a time.** -/
theorem cover_upto (hx : Continuous x) (hloc : ∀ s, LocArc x s) {c0 : ℂ} (h0 : Tendsto x atBot (𝓝 c0))
    (hc0 : c0 ∉ range x) {F : Set ℂ}
    (hstart : (∃ s0, InjOn x (Iic s0)) ∨ c0 ∉ F ∧ ∀ s0, ∃ s ≤ s0, Disjoint (x '' Iic s) F) (c : ℝ) :
    ArcCover x (Iic c) (closure (x '' Iic c) ∩ F) := by
  have split : ∀ s, s < c → x '' Iic c = x '' Iic s ∪ x '' Icc s c := fun s hs => by
    rw [← image_union, Iic_union_Icc_eq_Iic hs.le]
  rcases hstart with ⟨s0, hi⟩ | ⟨hF, hd⟩
  · set s := min s0 (c - 1) with hs
    have hsc : s < c := (min_le_right _ _).trans_lt (by linarith)
    refine ((cover_start hx h0 hc0 (hi.mono (Iic_subset_Iic.2 (min_le_left _ _)))).union
      (cover_Icc hx hloc hsc)).mono (union_subset (Iic_subset_Iic.2 hsc.le) Icc_subset_Iic_self) ?_
    refine inter_subset_left.trans ?_
    rw [split s hsc, closure_union, (isCompact_Icc.image hx).isClosed.closure_eq]
  · obtain ⟨s, hs, hdis⟩ := hd (c - 1)
    have hsc : s < c := by linarith
    refine (cover_Icc hx hloc hsc).mono Icc_subset_Iic_self fun p hp => ?_
    rcases closure_Iic hx h0 c hp.1 with rfl | h
    · exact absurd hp.2 hF
    rw [split s hsc] at h
    exact h.resolve_left fun h' => hdis.le_bot ⟨h', hp.2⟩

/-- **The whole path**, when it has a limit at the end and is simple near it. -/
theorem cover_all (hx : Continuous x) (hloc : ∀ s, LocArc x s) {c0 c1 : ℂ} (h0 : Tendsto x atBot (𝓝 c0))
    (hc0 : c0 ∉ range x) (h1 : Tendsto x atTop (𝓝 c1)) (hc1 : c1 ∉ range x) {F : Set ℂ}
    (hstart : (∃ s0, InjOn x (Iic s0)) ∨ c0 ∉ F ∧ ∀ s0, ∃ s ≤ s0, Disjoint (x '' Iic s) F)
    (hend : ∃ s1, InjOn x (Ici s1)) : ArcCover x univ (closure (range x) ∩ F) := by
  obtain ⟨s1, hi⟩ := hend
  set s := max s1 1 with hs
  have h0s : (0 : ℝ) < s := zero_lt_one.trans_le (le_max_right _ _)
  refine (((cover_upto hx hloc h0 hc0 hstart 0).union (cover_Icc hx hloc h0s)).union
    (cover_end hx h1 (s := s) (hi.mono (Ici_subset_Ici.2 (show s1 ≤ s from le_max_left _ _)))
      fun h => hc1 (image_subset_range _ _ h))).mono (subset_univ _) fun p hp => ?_
  have h2 : range x = x '' Iic 0 ∪ x '' Icc 0 s ∪ x '' Ici s := by
    rw [← image_union, ← image_union, Iic_union_Icc_eq_Iic h0s.le, Iic_union_Ici, image_univ]
  have h3 := hp.1
  rw [h2, closure_union, closure_union, (isCompact_Icc.image hx).isClosed.closure_eq] at h3
  rcases h3 with (h3 | h3) | h3
  · exact Or.inl (Or.inl ⟨h3, hp.2⟩)
  · exact Or.inl (Or.inr h3)
  · exact Or.inr h3

end IGBlueprint.PrintedIV.OneSidedRays
