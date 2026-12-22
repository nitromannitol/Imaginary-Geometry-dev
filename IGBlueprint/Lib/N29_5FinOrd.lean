import IGBlueprint.Lib.N29_5FinPack

/-!
# Node 29.5: ordered proper lines and their contacts

`lineArc f` is the compactified line in diamond coordinates, an arc from `-1` to `1`. For `Below f g`
(the line `f` lies weakly below `g`) every path from `-1` to `1` in the closed region between the two
lines passes through every contact point (`hit`). Hence the two lines visit their contacts in the
same order (`contact_lt`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1

/-! ### The clock of the compactified line -/

def lt (t : ℝ) : ℝ := Real.log (t / (1 - t))

theorem lt_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < t / (1 - t) :=
  div_pos ht.1 (sub_pos.2 ht.2)

theorem exists_lt (x : ℝ) : ∃ t ∈ Ioo (0 : ℝ) 1, lt t = x := by
  have h := Real.exp_pos x
  refine ⟨Real.exp x / (1 + Real.exp x), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
  have e : Real.exp x / (1 + Real.exp x) / (1 - Real.exp x / (1 + Real.exp x)) = Real.exp x := by
    field_simp
    ring
  rw [lt, e, Real.log_exp]

theorem lt_strictMono : StrictMonoOn lt (Ioo 0 1) := fun s hs t ht h => by
  refine Real.log_lt_log (lt_pos hs) ?_
  rw [div_lt_div_iff₀ (sub_pos.2 hs.2) (sub_pos.2 ht.2)]
  nlinarith

theorem continuousOn_lt : ContinuousOn lt (Ioo 0 1) := by
  refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    fun t ht => (sub_pos.2 ht.2).ne') fun t ht => (lt_pos ht).ne'

theorem tendsto_lt_zero : Tendsto lt (𝓝[>] 0) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : ContinuousAt (fun t : ℝ => t / (1 - t)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have h := this.tendsto
    simp only [zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    exact lt_pos ht

theorem lt_one_sub {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : lt (1 - t) = -lt t := by
  have h1 := ht.1.ne'
  have h2 := (sub_pos.2 ht.2).ne'
  rw [lt, lt, ← Real.log_inv, inv_div, sub_sub_cancel]

theorem tendsto_lt_one : Tendsto lt (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (mem_Iio.1 ht)
  refine (tendsto_neg_atBot_atTop.comp (tendsto_lt_zero.comp h1)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
  show -lt (1 - t) = lt t
  rw [lt_one_sub ht, neg_neg]

/-- The compactified line in diamond coordinates. -/
def lineArc (f : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 0 then -1 else if 1 ≤ t then 1 else pk (f (lt t))

variable {f g : ℝ → ℂ}

theorem lineArc_zero : lineArc f 0 = -1 := by simp [lineArc]

theorem lineArc_one : lineArc f 1 = 1 := by
  rw [lineArc, ite_eq_right (by norm_num), ite_eq_left le_rfl]

theorem lineArc_mid {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : lineArc f t = pk (f (lt t)) := by
  rw [lineArc, ite_eq_right (not_le.2 ht.1), ite_eq_right (not_le.2 ht.2)]

theorem lineArc_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : lineArc f t ∈ Diam := by
  rw [lineArc_mid ht]; exact pk_mem _

theorem Icc_cases {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases ht.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem mem_Ioo_of_Diam {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : lineArc f t ∈ Diam) :
    t ∈ Ioo (0 : ℝ) 1 := by
  rcases Icc_cases ht with rfl | rfl | h'
  · rw [lineArc_zero] at h; exact absurd h neg_one_notMem_Diam
  · rw [lineArc_one] at h; exact absurd h one_notMem_Diam
  · exact h'

theorem lineArc_range : lineArc f '' Ioo 0 1 = pk '' range f := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨lt t, rfl⟩, (lineArc_mid ht).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := exists_lt x
    exact ⟨t, ht, lineArc_mid ht⟩

theorem lineArc_continuousOn (hf : ProperLine f) : ContinuousOn (lineArc f) (Icc 0 1) := by
  intro t ht
  rcases Icc_cases ht with rfl | rfl | h
  · have h1 : Tendsto (lineArc f) (𝓝[>] 0) (𝓝 (-1)) := by
      refine (tendsto_pk_left (g := fun t => f (lt t)) (hf.lo.comp tendsto_lt_zero)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact (lineArc_mid ht).symm
    have h2 : ContinuousWithinAt (lineArc f) (insert 0 (Ioi 0)) 0 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, lineArc_zero]; exact h1)
    exact h2.mono fun x hx => hx.1.eq_or_lt.imp Eq.symm id
  · have h1 : Tendsto (lineArc f) (𝓝[<] 1) (𝓝 1) := by
      refine (tendsto_pk_right (g := fun t => f (lt t)) (hf.hi.comp tendsto_lt_one)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      exact (lineArc_mid ht).symm
    have h2 : ContinuousWithinAt (lineArc f) (insert 1 (Iio 1)) 1 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, lineArc_one]; exact h1)
    exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id
  · have h1 : ContinuousAt (fun t => pk (f (lt t))) t :=
      (continuous_pk.comp hf.cont).continuousAt.comp (f := lt)
        (continuousOn_lt.continuousAt (Ioo_mem_nhds h.1 h.2))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    exact (lineArc_mid hs).symm

theorem lineArc_injOn (hf : ProperLine f) : InjOn (lineArc f) (Icc 0 1) := by
  intro s hs t ht h
  rcases Icc_cases hs with rfl | rfl | hs'
  · rcases Icc_cases ht with rfl | rfl | ht'
    · rfl
    · rw [lineArc_zero, lineArc_one] at h; norm_num at h
    · rw [lineArc_zero] at h; exact absurd (h ▸ lineArc_mem ht') neg_one_notMem_Diam
  · rcases Icc_cases ht with rfl | rfl | ht'
    · rw [lineArc_zero, lineArc_one] at h; norm_num at h
    · rfl
    · rw [lineArc_one] at h; exact absurd (h ▸ lineArc_mem ht') one_notMem_Diam
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (h ▸ lineArc_mem hs')
    rw [lineArc_mid hs', lineArc_mid ht'] at h
    exact lt_strictMono.injOn hs' ht' (hf.inj (pk_injective h))

/-! ### Ordered lines -/

theorem mem_closure_upSet (hf : ProperLine f) {z : ℂ} :
    z ∈ closure (upSet f) ↔ z ∉ downSet f := by
  obtain ⟨hU, hD, hd, hc, -, -, -, -, hr⟩ := hf.sides'
  refine ⟨fun h hz => Set.disjoint_left.1 (hd.closure_left hD) h hz, fun h => ?_⟩
  by_cases hz : z ∈ range f
  · exact (hr hz).1
  · exact subset_closure ((hc ▸ hz : z ∈ upSet f ∪ downSet f).resolve_right h)

theorem mem_closure_downSet (hf : ProperLine f) {z : ℂ} :
    z ∈ closure (downSet f) ↔ z ∉ upSet f := by
  obtain ⟨hU, hD, hd, hc, -, -, -, -, hr⟩ := hf.sides'
  refine ⟨fun h hz => Set.disjoint_right.1 (hd.closure_right hU) h hz, fun h => ?_⟩
  by_cases hz : z ∈ range f
  · exact (hr hz).2
  · exact subset_closure ((hc ▸ hz : z ∈ upSet f ∪ downSet f).resolve_left h)

theorem range_notMem_sides (hf : ProperLine f) (t : ℝ) : f t ∉ upSet f ∧ f t ∉ downSet f := by
  have h := hf.sides'.2.2.2.1
  have h2 : f t ∉ upSet f ∪ downSet f := by rw [h]; exact fun h => h ⟨t, rfl⟩
  exact ⟨fun h3 => h2 (Or.inl h3), fun h3 => h2 (Or.inr h3)⟩

theorem mem_range_of_notMem (hf : ProperLine f) {z : ℂ} (h1 : z ∉ upSet f) (h2 : z ∉ downSet f) :
    z ∈ range f := by
  have h := hf.sides'.2.2.2.1
  by_contra hz
  have : z ∈ upSet f ∪ downSet f := h ▸ hz
  exact this.elim h1 h2

/-- The line `f` lies weakly below `g`. -/
def Below (f g : ℝ → ℂ) : Prop := downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f

theorem Below.trans {k : ℝ → ℂ} (h : Below f g) (h' : Below g k) : Below f k :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Below.refl (f : ℝ → ℂ) : Below f f := ⟨Subset.rfl, Subset.rfl⟩

theorem down_subset (hf : ProperLine f) (hg : ProperLine g) (h : ∀ t, g t ∉ downSet f) :
    downSet f ⊆ downSet g := by
  obtain ⟨hU, hD, hd, hc, hUc, hDc, -, ⟨Y₁, hY₁⟩, -⟩ := hf.sides'
  obtain ⟨hU', hD', hd', hc', hUc', hDc', -, ⟨Y₂, hY₂⟩, -⟩ := hg.sides'
  refine hDc.subset_right_of_subset_union hU' hD' hd' (fun z hz => ?_)
    ⟨_, hY₁ (min Y₁ Y₂) (min_le_left _ _), hY₂ (min Y₁ Y₂) (min_le_right _ _)⟩
  rw [hc']
  rintro ⟨t, rfl⟩
  exact h t hz

theorem up_subset (hf : ProperLine f) (hg : ProperLine g) (h : ∀ t, f t ∉ upSet g) :
    upSet g ⊆ upSet f := by
  obtain ⟨hU, hD, hd, hc, hUc, hDc, ⟨Y₁, hY₁⟩, -, -⟩ := hf.sides'
  obtain ⟨hU', hD', hd', hc', hUc', hDc', ⟨Y₂, hY₂⟩, -, -⟩ := hg.sides'
  refine hUc'.subset_left_of_subset_union hU hD hd (fun z hz => ?_)
    ⟨_, hY₂ (max Y₁ Y₂) (le_max_right _ _), hY₁ (max Y₁ Y₂) (le_max_left _ _)⟩
  rw [hc]
  rintro ⟨t, rfl⟩
  exact h t hz

theorem below_of_up (hf : ProperLine f) (hg : ProperLine g) (h : range g ⊆ closure (upSet f)) :
    Below f g := by
  have h1 := down_subset hf hg fun t => (mem_closure_upSet hf).1 (h ⟨t, rfl⟩)
  exact ⟨h1, up_subset hf hg fun t => (mem_closure_downSet hg).1
    (closure_mono h1 (hf.sides'.2.2.2.2.2.2.2.2 ⟨t, rfl⟩).2)⟩

theorem below_of_down (hf : ProperLine f) (hg : ProperLine g) (h : range f ⊆ closure (downSet g)) :
    Below f g := by
  have h1 := up_subset hf hg fun t => (mem_closure_downSet hg).1 (h ⟨t, rfl⟩)
  exact ⟨down_subset hf hg fun t => (mem_closure_upSet hf).1
    (closure_mono h1 (hg.sides'.2.2.2.2.2.2.2.2 ⟨t, rfl⟩).1), h1⟩

theorem Below.up (h : Below f g) (hg : ProperLine g) (t : ℝ) : g t ∉ downSet f := fun h' =>
  (range_notMem_sides hg t).2 (h.1 h')

theorem Below.down (h : Below f g) (hf : ProperLine f) (t : ℝ) : f t ∉ upSet g := fun h' =>
  (range_notMem_sides hf t).1 (h.2 h')

/-! ### Paths between two ordered lines -/

/-- The closed region between two lines, in diamond coordinates, with the two ends. -/
def Adm (f g : ℝ → ℂ) : Set ℂ :=
  {w | (w ∈ Diam ∨ w = 1 ∨ w = -1) ∧ w ∉ pk '' upSet g ∧ w ∉ pk '' downSet f}

theorem pk_image_iff {S : Set ℂ} {z : ℂ} : pk z ∈ pk '' S ↔ z ∈ S := pk_injective.mem_set_image

theorem one_mem_Adm : (1 : ℂ) ∈ Adm f g :=
  ⟨Or.inr (Or.inl rfl), fun ⟨z, _, h⟩ => one_notMem_Diam (h ▸ pk_mem z),
    fun ⟨z, _, h⟩ => one_notMem_Diam (h ▸ pk_mem z)⟩

theorem neg_one_mem_Adm : (-1 : ℂ) ∈ Adm f g :=
  ⟨Or.inr (Or.inr rfl), fun ⟨z, _, h⟩ => neg_one_notMem_Diam (h ▸ pk_mem z),
    fun ⟨z, _, h⟩ => neg_one_notMem_Diam (h ▸ pk_mem z)⟩

theorem pk_mem_Adm {z : ℂ} (h1 : z ∉ upSet g) (h2 : z ∉ downSet f) : pk z ∈ Adm f g :=
  ⟨Or.inl (pk_mem z), fun h => h1 (pk_image_iff.1 h), fun h => h2 (pk_image_iff.1 h)⟩

theorem arc_mem_Adm {k : ℝ → ℂ} (hk : ProperLine k) (h1 : Below f k) (h2 : Below k g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : lineArc k t ∈ Adm f g := by
  rcases Icc_cases ht with rfl | rfl | h
  · rw [lineArc_zero]; exact neg_one_mem_Adm
  · rw [lineArc_one]; exact one_mem_Adm
  · rw [lineArc_mid h]; exact pk_mem_Adm (h2.down hk _) (h1.up hk _)

/-- A connected set above a path from `-1` to `1` sees the path like the lower half circle. -/
theorem turn_of_top {v : ℝ → ℂ} (hv : ContinuousOn v (Icc 0 1)) (h0 : v 0 = -1) (h1 : v 1 = 1)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Diam ∨ v t = 1 ∨ v t = -1) {S : Set ℂ} (hS : IsPreconnected S)
    (hSD : S ⊆ Diam) (hSv : ∀ t ∈ Icc (0 : ℝ) 1, v t ∉ S) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyS : ∀ s ∈ Ico y 1, (s : ℂ) * Complex.I ∈ S) {z : ℂ} (hz : z ∈ S) :
    turn v 0 1 z = turn botArc 0 1 z := by
  set R : Set ℂ := (fun s : ℝ => (s : ℂ) * Complex.I) '' Ici y with hR
  have hRc : IsPreconnected R := isPreconnected_Ici.image _
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hyR : (y : ℂ) * Complex.I ∈ R := ⟨y, mem_Ici.2 le_rfl, rfl⟩
  have hc : IsPreconnected (S ∪ R) :=
    hS.union _ (hyS y ⟨le_rfl, hy.2⟩) hyR hRc
  have hb : ¬ IsBounded (S ∪ R) := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset subset_union_right)
    have h := hC _ ⟨max y (|C| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    linarith [le_max_right y (|C| + 1), le_abs_self (max y (|C| + 1)), le_abs_self C]
  have hvR : ∀ t ∈ Icc (0 : ℝ) 1, v t ∉ R := by
    rintro t ht ⟨s, hs, he⟩
    rcases lt_or_ge s 1 with h | h
    · exact hSv t ht (he ▸ hyS s ⟨hs, h⟩)
    · have hn : v t ∉ Diam := he ▸ I_mul_notMem_Diam (h.trans (le_abs_self s))
      rcases hD t ht with h2 | h2 | h2
      · exact hn h2
      · have := congrArg Complex.re (he.trans h2); simp at this
      · have := congrArg Complex.re (he.trans h2); simp at this
  refine turn_eq_of_unbounded zero_le_one zero_le_one hv continuous_botArc.continuousOn
    (h0.trans botArc_zero.symm) (h1.trans botArc_one.symm) hc (fun t ht h => ?_) (fun t ht h => ?_) hb
    (Or.inl hz)
  · exact h.elim (hSv t ht) (hvR t ht)
  · rcases h with h | ⟨s, hs, he⟩
    · have := Diam_subset_ball (hSD h)
      rw [mem_ball_zero_iff, norm_botArc] at this
      exact lt_irrefl _ this
    · have h2 := botArc_im ht
      rw [← he] at h2
      have h3 : y ≤ s := hs
      simp at h2
      linarith [hy.1]

/-- A connected set below a path from `-1` to `1` sees the path like the upper half circle. -/
theorem turn_of_bot {v : ℝ → ℂ} (hv : ContinuousOn v (Icc 0 1)) (h0 : v 0 = -1) (h1 : v 1 = 1)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Diam ∨ v t = 1 ∨ v t = -1) {S : Set ℂ} (hS : IsPreconnected S)
    (hSD : S ⊆ Diam) (hSv : ∀ t ∈ Icc (0 : ℝ) 1, v t ∉ S) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hyS : ∀ s ∈ Ico y 1, ((-s : ℝ) : ℂ) * Complex.I ∈ S) {z : ℂ} (hz : z ∈ S) :
    turn v 0 1 z = turn topArc 0 1 z := by
  set R : Set ℂ := (fun s : ℝ => ((-s : ℝ) : ℂ) * Complex.I) '' Ici y with hR
  have hRc : IsPreconnected R := isPreconnected_Ici.image _
    ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const).continuousOn
  have hyR : ((-y : ℝ) : ℂ) * Complex.I ∈ R := ⟨y, mem_Ici.2 le_rfl, rfl⟩
  have hc : IsPreconnected (S ∪ R) :=
    hS.union _ (hyS y ⟨le_rfl, hy.2⟩) hyR hRc
  have hb : ¬ IsBounded (S ∪ R) := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset subset_union_right)
    have h := hC _ ⟨max y (|C| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg] at h
    linarith [le_max_right y (|C| + 1), le_abs_self (max y (|C| + 1)), le_abs_self C]
  have hvR : ∀ t ∈ Icc (0 : ℝ) 1, v t ∉ R := by
    rintro t ht ⟨s, hs, he⟩
    rcases lt_or_ge s 1 with h | h
    · exact hSv t ht (he ▸ hyS s ⟨hs, h⟩)
    · have hn : v t ∉ Diam := he ▸ I_mul_notMem_Diam (by rw [abs_neg]; exact h.trans (le_abs_self s))
      rcases hD t ht with h2 | h2 | h2
      · exact hn h2
      · have := congrArg Complex.re (he.trans h2); simp at this
      · have := congrArg Complex.re (he.trans h2); simp at this
  refine turn_eq_of_unbounded zero_le_one zero_le_one hv continuous_topArc.continuousOn
    (h0.trans topArc_zero.symm) (h1.trans topArc_one.symm) hc (fun t ht h => ?_) (fun t ht h => ?_) hb
    (Or.inl hz)
  · exact h.elim (hSv t ht) (hvR t ht)
  · rcases h with h | ⟨s, hs, he⟩
    · have := Diam_subset_ball (hSD h)
      rw [mem_ball_zero_iff, norm_topArc] at this
      exact lt_irrefl _ this
    · have h2 := topArc_im ht
      rw [← he] at h2
      have h3 : y ≤ s := hs
      simp at h2
      linarith [hy.1]

theorem exists_top (hf : ProperLine f) :
    ∃ y ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ico y 1, (s : ℂ) * Complex.I ∈ pk '' upSet f := by
  obtain ⟨Y, hY⟩ := hf.sides'.2.2.2.2.2.2.1
  refine ⟨squeeze (max Y 1), ⟨?_, (abs_lt.1 (abs_squeeze_lt _)).2⟩, fun s hs => ?_⟩
  · rw [← squeeze_zero]; exact strictMono_squeeze (zero_lt_one.trans_le (le_max_right _ _))
  · have h0 : 0 < squeeze (max Y 1) := by
      rw [← squeeze_zero]; exact strictMono_squeeze (zero_lt_one.trans_le (le_max_right _ _))
    have h1 : |s| < 1 := by rw [abs_of_pos (h0.trans_le hs.1)]; exact hs.2
    refine ⟨(spread s : ℂ) * Complex.I, hY _ ?_, by rw [pk_I_mul, squeeze_spread h1]⟩
    have h2 := hs.1
    rw [← squeeze_spread h1, strictMono_squeeze.le_iff_le] at h2
    exact (le_max_left _ _).trans h2

theorem exists_bot (hf : ProperLine f) :
    ∃ y ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ico y 1, ((-s : ℝ) : ℂ) * Complex.I ∈ pk '' downSet f := by
  obtain ⟨Y, hY⟩ := hf.sides'.2.2.2.2.2.2.2.1
  have h0 : 0 < squeeze (max (-Y) 1) := by
    rw [← squeeze_zero]; exact strictMono_squeeze (zero_lt_one.trans_le (le_max_right _ _))
  refine ⟨squeeze (max (-Y) 1), ⟨h0, (abs_lt.1 (abs_squeeze_lt _)).2⟩, fun s hs => ?_⟩
  have h1 : |s| < 1 := by rw [abs_of_pos (h0.trans_le hs.1)]; exact hs.2
  refine ⟨((-spread s : ℝ) : ℂ) * Complex.I, hY _ ?_, by
    rw [pk_I_mul, squeeze_neg, squeeze_spread h1]⟩
  have h2 := hs.1
  rw [← squeeze_spread h1, strictMono_squeeze.le_iff_le] at h2
  linarith [(le_max_left (-Y) 1).trans h2]

theorem image_preconnected {S : Set ℂ} (h : IsPreconnected S) : IsPreconnected (pk '' S) :=
  h.image _ continuous_pk.continuousOn

theorem image_subset_Diam (S : Set ℂ) : pk '' S ⊆ Diam := by rintro _ ⟨z, -, rfl⟩; exact pk_mem z

/-- **Every path from `-1` to `1` between two ordered lines passes through each contact.** -/
theorem hit (hf : ProperLine f) (hg : ProperLine g) {W : Set ℂ} (hW : IsPathConnected W)
    (hm : (-1 : ℂ) ∈ W) (h1 : (1 : ℂ) ∈ W) (hWA : W ⊆ Adm f g) {z : ℂ} (hzf : z ∈ range f)
    (hzg : z ∈ range g) : pk z ∈ W := by
  by_contra hzW
  obtain ⟨ω, hω⟩ := hW.joinedIn _ hm _ h1
  have hωc : Continuous (ω.extend) := ω.continuous_extend
  have hωm : ∀ t, ω.extend t ∈ W := fun t => hω _
  have hK : IsCompact (range ω) := isCompact_range ω.continuous
  have hzK : pk z ∈ Diam ∩ (range ω)ᶜ := ⟨pk_mem z, by rintro ⟨t, ht⟩; exact hzW (ht ▸ hω t)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Diam.inter hK.isClosed.isOpen_compl) _ hzK
  have hcl : ∀ S : Set ℂ, z ∈ closure S → (ball (pk z) ε ∩ pk '' S).Nonempty := fun S hS => by
    have h2 : pk z ∈ closure (pk '' S) := image_closure_subset_closure_image continuous_pk ⟨z, hS, rfl⟩
    exact mem_closure_iff.1 h2 _ isOpen_ball (mem_ball_self hε)
  obtain ⟨p, hp1, hp2⟩ := hcl _ (hg.sides'.2.2.2.2.2.2.2.2 hzg).1
  obtain ⟨q, hq1, hq2⟩ := hcl _ (hf.sides'.2.2.2.2.2.2.2.2 hzf).2
  have hBc : IsPreconnected (ball (pk z) ε) := (convex_ball _ _).isPreconnected
  have hUc := image_preconnected hg.sides'.2.2.2.2.1
  have hDc := image_preconnected hf.sides'.2.2.2.2.2.1
  have hE : IsPreconnected (pk '' upSet g ∪ ball (pk z) ε ∪ pk '' downSet f) :=
    (hUc.union p hp2 hp1 hBc).union q (Or.inr hq1) hq2 hDc
  have hED : pk '' upSet g ∪ ball (pk z) ε ∪ pk '' downSet f ⊆ Diam :=
    union_subset (union_subset (image_subset_Diam _) fun w hw => (hball hw).1) (image_subset_Diam _)
  have hωU : ∀ t ∈ Icc (0 : ℝ) 1, ω.extend t ∉ pk '' upSet g := fun t _ => (hWA (hωm t)).2.1
  have hωL : ∀ t ∈ Icc (0 : ℝ) 1, ω.extend t ∉ pk '' downSet f := fun t _ => (hWA (hωm t)).2.2
  have hωE : ∀ t ∈ Icc (0 : ℝ) 1, ω.extend t ∉ pk '' upSet g ∪ ball (pk z) ε ∪ pk '' downSet f := by
    rintro t ht ((h | h) | h)
    · exact hωU t ht h
    · exact (hball h).2 ⟨_, rfl⟩
    · exact hωL t ht h
  have hωD : ∀ t ∈ Icc (0 : ℝ) 1, ω.extend t ∈ Diam ∨ ω.extend t = 1 ∨ ω.extend t = -1 :=
    fun t _ => (hWA (hωm t)).1
  obtain ⟨y₁, hy₁, hy₁S⟩ := exists_top hg
  obtain ⟨y₂, hy₂, hy₂S⟩ := exists_bot hf
  have t1 := turn_of_top hωc.continuousOn (by simp) (by simp) hωD hUc (image_subset_Diam _) hωU hy₁
    hy₁S hp2
  have t2 := turn_of_bot hωc.continuousOn (by simp) (by simp) hωD hDc (image_subset_Diam _) hωL hy₂
    hy₂S hq2
  have hcirc : ∀ {k : ℝ → ℂ}, (∀ t, ‖k t‖ = 1) → ∀ t ∈ Icc (0 : ℝ) 1,
      k t ∉ pk '' upSet g ∪ ball (pk z) ε ∪ pk '' downSet f := by
    intro k hk t _ h
    have := Diam_subset_ball (hED h)
    rw [mem_ball_zero_iff, hk] at this
    exact lt_irrefl _ this
  have t3 := turn_sub_const zero_le_one zero_le_one hωc.continuousOn continuous_botArc.continuousOn
    (by simp [botArc_zero]) (by simp [botArc_one]) hE hωE (hcirc norm_botArc)
    (Or.inl (Or.inl hp2)) (Or.inr hq2)
  have t4 := turn_bot_sub_top (Diam_subset_ball (hED (Or.inr hq2)))
  rw [t1, sub_self, t2] at t3
  have h5 : (2 : ℂ) * Real.pi * Complex.I = 0 := by rw [← t4]; linear_combination t3
  exact Complex.two_pi_I_ne_zero h5

theorem pathConnected_arc {k : ℝ → ℂ} (hk : ProperLine k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : IsPathConnected (lineArc k '' Icc s t) :=
  ((convex_Icc s t).isPathConnected ⟨s, left_mem_Icc.2 hst⟩).image'
    ((lineArc_continuousOn hk).mono (Icc_subset_Icc hs ht))

/-- **Two ordered lines visit their contacts in the same order.** -/
theorem contact_lt (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s s' t t' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h1 : lineArc f s = lineArc g s') (h2 : lineArc f t = lineArc g t')
    (hst : s < t) : s' < t' := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hne : s' ≠ t' := by
    rintro rfl
    exact hst.ne (lineArc_injOn hf hs ht (h1.trans h2.symm))
  refine lt_of_le_of_ne ?_ hne
  rcases Icc_cases ht with rfl | rfl | hti
  · exact absurd hst (not_lt.2 hs.1)
  · have : t' = 1 := lineArc_injOn hg ht' h11 (by rw [← h2, lineArc_one, lineArc_one])
    rw [this]; exact hs'.2
  · have ht'i : t' ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht' (h2 ▸ lineArc_mem hti)
    have hz : f (lt t) = g (lt t') := by
      rw [lineArc_mid hti, lineArc_mid ht'i] at h2; exact pk_injective h2
    have hW : IsPathConnected (lineArc f '' Icc 0 s ∪ lineArc g '' Icc s' 1) :=
      (pathConnected_arc hf le_rfl hs.1 hs.2).union (pathConnected_arc hg hs'.1 hs'.2 le_rfl)
        ⟨lineArc f s, ⟨s, right_mem_Icc.2 hs.1, rfl⟩, ⟨s', left_mem_Icc.2 hs'.2, h1.symm⟩⟩
    have key := hit hf hg hW (Or.inl ⟨0, left_mem_Icc.2 hs.1, lineArc_zero⟩)
      (Or.inr ⟨1, right_mem_Icc.2 hs'.2, lineArc_one⟩) (by
        rintro w (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact arc_mem_Adm hf (Below.refl f) hfg ⟨hr.1, hr.2.trans hs.2⟩
        · exact arc_mem_Adm hg hfg (Below.refl g) ⟨hs'.1.trans hr.1, hr.2⟩) (z := f (lt t))
      ⟨_, rfl⟩ ⟨_, hz.symm⟩
    rw [← lineArc_mid hti] at key
    rcases key with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
    · exact absurd (lineArc_injOn hf ⟨hr.1, hr.2.trans hs.2⟩ ht he) (hr.2.trans_lt hst).ne
    · rw [h2] at he
      rw [← lineArc_injOn hg ⟨hs'.1.trans hr.1, hr.2⟩ ht' he]
      exact hr.1

end IGBlueprint.Lib.N29_5Fin
