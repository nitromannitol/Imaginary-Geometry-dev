import IGBlueprint.Lib.N77_4StubTool

/-!
Node 77.4, first half, clause (a): the level of a pair of lines and the step which lowers it.

`u` is the lift of the first path, `v` of the second, and `v` lies between `u` and its translate by
one turn. The first path keeps two stubs, the parameter sets `t ≤ p` and `q ≤ t`. The level counts
the translates of `v` which meet at one point away from the stubs.
-/

open Set Filter Topology InteractingSLE IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve (arc IsArcFrom)
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N27_3Tripod
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N77_4

/-! ### Translates -/

def ut (f : ℝ → ℂ) (j : ℤ) : ℝ → ℂ := fun t => f t + turn j

theorem turn_neg' (j : ℤ) : turn (-j) = -turn j := by
  have h := turn_add j (-j)
  rw [add_neg_cancel, turn_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem turn_sub' (j k : ℤ) : turn (j - k) = turn j - turn k := by
  rw [sub_eq_add_neg, turn_add, turn_neg', ← sub_eq_add_neg]

theorem ut_zero (f : ℝ → ℂ) : ut f 0 = f := by
  funext t; simp [ut, turn_zero]

theorem ut_ut (f : ℝ → ℂ) (j k : ℤ) : ut (ut f j) k = ut f (j + k) := by
  funext t; simp only [ut, turn_add, add_assoc]

theorem mem_ut {f : ℝ → ℂ} {j : ℤ} {z : ℂ} : z ∈ range (ut f j) ↔ z - turn j ∈ range f := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [ut]⟩
  · rintro ⟨t, h⟩
    exact ⟨t, by simp only [ut, h, sub_add_cancel]⟩

theorem proper_ut {f : ℝ → ℂ} (h : ProperLine f) (j : ℤ) : ProperLine (ut f j) :=
  proper_add h (fullTurn * j)

theorem above_ut {f g : ℝ → ℂ} (h : Above f g) (j : ℤ) : Above (ut f j) (ut g j) :=
  Above.add h (fullTurn * j)

theorem upSet_ut (f : ℝ → ℂ) (j : ℤ) {y : ℂ} (h : y ∈ upSet f) : y + turn j ∈ upSet (ut f j) := by
  have e : upSet (ut f j) = (fun z => z + turn j) '' upSet f := upSet_add f (fullTurn * j)
  rw [e]
  exact ⟨y, h, rfl⟩

theorem above_self {f : ℝ → ℂ} (hf : ProperLine f) : Above f f :=
  hf.subset_closure_sides.trans inter_subset_left

/-! ### Sides of ordered lines -/

theorem closure_upSet_sub {f : ℝ → ℂ} (hf : ProperLine f) {y : ℂ} (h : y ∈ closure (upSet f))
    (hy : y ∉ range f) : y ∈ upSet f := by
  have h1 : y ∉ downSet f := fun hd => Set.disjoint_left.1 hf.disjoint_closure_up hd h
  have h2 : y ∈ upSet f ∪ downSet f := by
    rw [hf.sides.2.2.2.1]; exact hy
  exact h2.resolve_right h1

theorem closure_downSet_sub {f : ℝ → ℂ} (hf : ProperLine f) {y : ℂ} (h : y ∈ closure (downSet f))
    (hy : y ∉ range f) : y ∈ downSet f := by
  have h1 : y ∉ upSet f := fun hd => Set.disjoint_left.1 hf.disjoint_closure_down hd h
  have h2 : y ∈ upSet f ∪ downSet f := by
    rw [hf.sides.2.2.2.1]; exact hy
  exact h2.resolve_left h1

theorem up_not_range {f : ℝ → ℂ} (hf : ProperLine f) {y : ℂ} (h : y ∈ upSet f) : y ∉ range f := by
  have h2 : y ∈ upSet f ∪ downSet f := Or.inl h
  rwa [hf.sides.2.2.2.1] at h2

theorem down_not_range {f : ℝ → ℂ} (hf : ProperLine f) {y : ℂ} (h : y ∈ downSet f) :
    y ∉ range f := by
  have h2 : y ∈ upSet f ∪ downSet f := Or.inr h
  rwa [hf.sides.2.2.2.1] at h2

/-- A common point of the outer two of three ordered lines is on the middle one. -/
theorem between3 {f g h : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h)
    (h1 : Above f g) (h2 : Above g h) {z : ℂ} (z1 : z ∈ range f) (z2 : z ∈ range h) :
    z ∈ range g := by
  by_contra hc
  have h3 : z ∈ upSet g ∪ downSet g := by
    rw [hg.sides.2.2.2.1]; exact hc
  rcases h3 with h3 | h3
  · exact Set.disjoint_left.1 hg.disjoint_closure_down h3 (Above.dual hf hg h1 z1)
  · exact Set.disjoint_left.1 hg.disjoint_closure_up h3 (h2 z2)

theorem chain {F : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i)) (h : ∀ i, Above (F i) (F (i + 1)))
    {i k : ℤ} (hik : i ≤ k) : Above (F i) (F k) := by
  induction k, hik using Int.le_induction with
  | base => exact above_self (hF i)
  | succ k _ ih => exact Above.trans (hF i) (hF k) ih (h k)

/-- The open strip between two neighbours of an ordered family meets no line of the family. -/
theorem gap_free {F : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i))
    (hm : ∀ i k, i ≤ k → Above (F i) (F k)) {y : ℂ} (h0 : y ∈ upSet (F 0)) (h1 : y ∈ downSet (F 1))
    (i : ℤ) : y ∉ range (F i) := by
  intro hy
  rcases le_or_gt i 0 with hi | hi
  · exact Set.disjoint_left.1 (hF 0).disjoint_closure_down h0
      (Above.dual (hF i) (hF 0) (hm i 0 hi) hy)
  · exact Set.disjoint_left.1 (hF 1).disjoint_closure_up h1 (hm 1 i (by omega) hy)

/-- Translates of the open strip are disjoint. -/
theorem gap_once {F : ℤ → ℝ → ℂ} (hF : ∀ i, ProperLine (F i))
    (hm : ∀ i k, i ≤ k → Above (F i) (F k)) (hs : ∀ i j, F (i + j) = ut (F i) j) {y : ℂ} {j : ℤ}
    (h0 : y ∈ upSet (F 0)) (h1 : y ∈ downSet (F 1)) (h0' : y + turn j ∈ upSet (F 0))
    (h1' : y + turn j ∈ downSet (F 1)) : j = 0 := by
  have key : ∀ (w : ℂ) (k : ℤ), 0 < k → w ∈ upSet (F 0) → w + turn k ∈ downSet (F 1) → False := by
    intro w k hk hw hw'
    have h2 : w + turn k ∈ upSet (F k) := by
      have := upSet_ut (F 0) k hw
      rwa [← hs 0 k, zero_add] at this
    have h3 : w + turn k ∈ upSet (F 1) :=
      Above.up_subset (hF 1) (hF k) (hm 1 k (by omega)) h2
    exact Set.disjoint_left.1 (hF 1).sides.2.2.1 h3 hw'
  rcases lt_trichotomy j 0 with h | h | h
  · exact absurd (key (y + turn j) (-j) (by omega) h0'
      (by rw [turn_neg', add_neg_cancel_right]; exact h1)) id
  · exact h
  · exact absurd (key y j h h0 h1') id

/-! ### Arcs of one line inside another -/

theorem proper_map {f : ℝ → ℂ} (hf : ProperLine f) : IsProperMap f := by
  have hco : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    have : ∀ F : Filter ℝ, Tendsto (Complex.re ∘ f) F atBot ∨ Tendsto (Complex.re ∘ f) F atTop →
        Tendsto f F (cocompact ℂ) := by
      intro F hF
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      rcases hF with hF | hF
      · refine tendsto_atTop_mono (fun t => ?_) (tendsto_abs_atBot_atTop.comp hF)
        exact Complex.abs_re_le_norm (f t)
      · refine tendsto_atTop_mono (fun t => ?_) (tendsto_abs_atTop_atTop.comp hF)
        exact Complex.abs_re_le_norm (f t)
    rw [cocompact_eq_atBot_atTop]
    exact Tendsto.sup (this _ (Or.inl hf.lo)) (this _ (Or.inr hf.hi))
  exact (isProperMap_iff_tendsto_cocompact).2 ⟨hf.cont, hco⟩

theorem arc_of_sub {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {x y : ℝ} (hxy : x < y)
    (h : g '' Icc x y ⊆ range f) : ∃ a b, a < b ∧ f '' Icc a b = g '' Icc x y := by
  set K := g '' Icc x y with hK
  have Kc : IsCompact K := isCompact_Icc.image hg.cont
  have Kp : IsPreconnected K := isPreconnected_Icc.image _ hg.cont.continuousOn
  set A := f ⁻¹' K with hA
  have hfA : f '' A = K := image_preimage_eq_of_subset h
  have Ac : IsCompact A :=
    (proper_map hf).isCompact_preimage Kc
  have Ap : IsPreconnected A := by
    refine ((proper_embedding hf).toIsInducing.isPreconnected_image).1 ?_
    rw [hfA]; exact Kp
  have An : A.Nonempty := by
    obtain ⟨t, ht⟩ := h ⟨x, left_mem_Icc.2 hxy.le, rfl⟩
    exact ⟨t, x, left_mem_Icc.2 hxy.le, ht.symm⟩
  have e : A = Icc (sInf A) (sSup A) :=
    eq_Icc_of_connected_compact ⟨An, Ap⟩ Ac
  refine ⟨sInf A, sSup A, ?_, by rw [← e, hfA]⟩
  obtain ⟨t₁, ht₁⟩ := h ⟨x, left_mem_Icc.2 hxy.le, rfl⟩
  obtain ⟨t₂, ht₂⟩ := h ⟨y, right_mem_Icc.2 hxy.le, rfl⟩
  have m1 : t₁ ∈ A := ⟨x, left_mem_Icc.2 hxy.le, ht₁.symm⟩
  have m2 : t₂ ∈ A := ⟨y, right_mem_Icc.2 hxy.le, ht₂.symm⟩
  have ne : t₁ ≠ t₂ := fun h' => hxy.ne (hg.inj (by rw [← ht₁, ← ht₂, h']))
  have b1 := csInf_le Ac.bddBelow m1
  have b2 := csInf_le Ac.bddBelow m2
  have c1 := le_csSup Ac.bddAbove m1
  have c2 := le_csSup Ac.bddAbove m2
  rcases lt_or_gt_of_ne ne with h' | h'
  · linarith
  · linarith

theorem shares_flip {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Shares f g) :
    Shares g f := by
  obtain ⟨s, u, hsu, hsub⟩ := h
  obtain ⟨a, b, hab, e⟩ := arc_of_sub hg hf hsu hsub
  exact ⟨a, b, hab, by rw [e]; exact image_subset_range _ _⟩

/-! ### Pushing a line into the strip between two walls -/

def Inner (a c : ℝ → ℂ) (y : ℂ) : Prop :=
  (y ∈ upSet a ∧ y ∈ downSet c) ∨ (y ∈ range a ∧ y ∈ range c)

/-- The passage which runs along a line. -/
def linePass (f : ℝ → ℂ) : Passage := ⟨univ, f, fun _ _ => 0, 0⟩

theorem linePass_line {f : ℝ → ℂ} (h : ProperLine f) : (linePass f).line :=
  ⟨rfl, h.cont, h.inj, h.lo, h.hi⟩

theorem push {a c f : ℝ → ℂ} (ha : ProperLine a) (hc : ProperLine c) (hf : ProperLine f)
    (h1 : Above a f) (h2 : Above f c) {r0 r1 : ℝ} (hr : r0 < r1)
    (x0 : f r0 ∉ range a) (y0 : f r0 ∉ range c) (x1 : f r1 ∉ range a) (y1 : f r1 ∉ range c)
    (na : ¬Shares f a) (nc : ¬Shares f c) :
    ∃ g : ℝ → ℂ, ProperLine g ∧ Above a g ∧ Above g c ∧ EqOn g f (Iic r0 ∪ Ici r1) ∧
      (∀ t ∈ Ioo r0 r1, Inner a c (g t)) ∧ ¬Shares g a ∧ ¬Shares g c := by
  have hac : Above a c := Above.trans ha hf h1 h2
  have htw : TwoWalls (linePass a) (linePass c) := ⟨linePass_line ha, linePass_line hc, hac⟩
  have d1 : Disjoint (range f) (downSet a) := Set.disjoint_left.2 fun z hz hd =>
    Set.disjoint_left.1 ha.disjoint_closure_up hd (h1 hz)
  have d2 : Disjoint (range f) (upSet c) := Set.disjoint_left.2 fun z hz hu =>
    Set.disjoint_left.1 hc.disjoint_closure_down hu (Above.dual hf hc h2 hz)
  have m : ∀ r, f r ∉ range a → f r ∉ range c → f r ∈ upSet a ∩ downSet c := fun r u v =>
    ⟨closure_upSet_sub ha (h1 (mem_range_self r)) u,
      closure_downSet_sub hc (Above.dual hf hc h2 (mem_range_self r)) v⟩
  obtain ⟨γ, ⟨γc, γi, γ0, γ1⟩, hγ⟩ := tool (a := linePass a) (c := linePass c) htw hf d1 d2 hr
    (m r0 x0 y0) (m r1 x1 y1)
  set χ : ℝ → ℝ := fun t => max 0 (min 1 ((t - r0) / (r1 - r0))) with hχ
  have χc : Continuous χ := by rw [hχ]; fun_prop
  have χm : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have d0 : 0 < r1 - r0 := by linarith
  have χmid : ∀ t ∈ Icc r0 r1, χ t = (t - r0) / (r1 - r0) := fun t ht => by
    have e1 : (t - r0) / (r1 - r0) ≤ 1 := (div_le_one d0).2 (by linarith [ht.2])
    have e0 : 0 ≤ (t - r0) / (r1 - r0) := div_nonneg (by linarith [ht.1]) d0.le
    simp only [hχ, min_eq_right e1, max_eq_right e0]
  have χ0 : χ r0 = 0 := by rw [χmid r0 (left_mem_Icc.2 hr.le), sub_self, zero_div]
  have χ1 : χ r1 = 1 := by rw [χmid r1 (right_mem_Icc.2 hr.le), div_self d0.ne']
  set g : ℝ → ℂ := fun t => if t ≤ r0 then f t else if t ≤ r1 then γ (χ t) else f t with hg
  have gl : ∀ t ≤ r0, g t = f t := fun t ht => if_pos ht
  have gm : ∀ t ∈ Icc r0 r1, g t = γ (χ t) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, gl r0 le_rfl, χ0, γ0]
    · simp only [hg, if_neg (not_le.2 h), if_pos ht.2]
  have gr : ∀ t, r1 ≤ t → g t = f t := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, gm r1 (right_mem_Icc.2 hr.le), χ1, γ1]
    · have : ¬t ≤ r0 := not_le.2 (hr.trans h)
      simp only [hg, if_neg this, if_neg (not_le.2 h)]
  have geq : EqOn g f (Iic r0 ∪ Ici r1) := fun t ht => ht.elim (gl t) (gr t)
  have gcont : Continuous g := by
    have hγc : Continuous fun t => γ (χ t) := γc.comp_continuous χc χm
    have inner : Continuous fun t => if t ≤ r1 then γ (χ t) else f t := by
      refine Continuous.if_le hγc hf.cont continuous_id continuous_const fun t ht => ?_
      have ht' : t = r1 := ht
      rw [ht', χ1, γ1]
    refine Continuous.if_le hf.cont inner continuous_id continuous_const fun t ht => ?_
    have ht' : t = r0 := ht
    rw [ht', if_pos hr.le, χ0, γ0]
  have cross : ∀ s ∈ Icc r0 r1, ∀ t, t ∈ Iic r0 ∪ Ici r1 → g s = g t → s = t := by
    intro s hs t ht h
    rw [gm s hs, geq ht] at h
    have hz : γ (χ s) ∈ arc γ := mem_image_of_mem γ (χm s)
    have hmem : γ (χ s) ∈ f '' (Iic r0 ∪ Ici r1) := ⟨t, ht, h.symm⟩
    rcases (hγ _ hz).2 hmem with e | e
    · have h3 : χ s = 0 := γi (χm s) (left_mem_Icc.2 zero_le_one) (e.trans γ0.symm)
      have h4 : t = r0 := hf.inj (h ▸ e)
      rw [χmid s hs] at h3
      rcases div_eq_zero_iff.1 h3 with h5 | h5
      · rw [h4]; linarith
      · exact absurd h5 d0.ne'
    · have h3 : χ s = 1 := γi (χm s) (right_mem_Icc.2 zero_le_one) (e.trans γ1.symm)
      have h4 : t = r1 := hf.inj (h ▸ e)
      rw [χmid s hs, div_eq_one_iff_eq d0.ne'] at h3
      rw [h4]; linarith
  have split : ∀ t, t ∈ Icc r0 r1 ∨ t ∈ Iic r0 ∪ Ici r1 := fun t => by
    rcases le_total t r0 with h | h
    · exact Or.inr (Or.inl h)
    rcases le_total t r1 with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr h')
  have ginj : Function.Injective g := by
    intro s t h
    rcases split s with hs | hs <;> rcases split t with ht | ht
    · rw [gm s hs, gm t ht] at h
      have h3 := γi (χm s) (χm t) h
      rw [χmid s hs, χmid t ht, div_left_inj' d0.ne'] at h3
      linarith
    · exact cross s hs t ht h
    · exact (cross t ht s hs h.symm).symm
    · rw [geq hs, geq ht] at h
      exact hf.inj h
  have gp : ProperLine g := by
    refine ⟨gcont, ginj, hf.lo.congr' ?_, hf.hi.congr' ?_⟩
    · filter_upwards [eventually_le_atBot r0] with t ht
      simp only [Function.comp, gl t ht]
    · filter_upwards [eventually_ge_atTop r1] with t ht
      simp only [Function.comp, gr t ht]
  have gin : ∀ t ∈ Ioo r0 r1, Inner a c (g t) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    rw [gm t ht']
    exact (hγ _ (mem_image_of_mem γ (χm t))).1
  have gcl : ∀ t, g t ∈ closure (upSet a) ∧ g t ∈ closure (downSet c) := by
    intro t
    have old : ∀ s, f s ∈ closure (upSet a) ∧ f s ∈ closure (downSet c) := fun s =>
      ⟨h1 (mem_range_self s), Above.dual hf hc h2 (mem_range_self s)⟩
    rcases split t with h | h
    swap
    · rw [geq h]; exact old t
    rcases eq_or_lt_of_le h.1 with e | e
    · rw [← e, gl r0 le_rfl]; exact old r0
    rcases eq_or_lt_of_le h.2 with e' | e'
    · rw [e', gr r1 le_rfl]; exact old r1
    rcases gin t ⟨e, e'⟩ with ⟨u, v⟩ | ⟨u, v⟩
    · exact ⟨subset_closure u, subset_closure v⟩
    · exact ⟨ha.subset_closure_sides.trans inter_subset_left u,
        hc.subset_closure_sides.trans inter_subset_right v⟩
  have gA : Above a g := by
    rintro _ ⟨t, rfl⟩; exact (gcl t).1
  have gC : Above g c := above_of_subset_down hc gp (by rintro _ ⟨t, rfl⟩; exact (gcl t).2)
  have share : ∀ w : ℝ → ℂ, ProperLine w → ¬Shares f w →
      (∀ y, Inner a c y → y ∈ range w → y ∈ range f) → ¬Shares g w := by
    rintro w hw nw hin ⟨s, u, hsu, hsub⟩
    have stub : ∀ x y : ℝ, x < y → Icc x y ⊆ Icc s u → Icc x y ⊆ Iic r0 ∪ Ici r1 → False := by
      intro x y hxy h3 h4
      refine nw ⟨x, y, hxy, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [← geq (h4 ht)]
      exact hsub ⟨t, h3 ht, rfl⟩
    have mid : ∀ x y : ℝ, x < y → Icc x y ⊆ Icc s u → Icc x y ⊆ Ioo r0 r1 → False := by
      intro x y hxy h3 h4
      have hsubf : g '' Icc x y ⊆ range f := by
        rintro _ ⟨t, ht, rfl⟩
        exact hin _ (gin t (h4 ht)) (hsub ⟨t, h3 ht, rfl⟩)
      obtain ⟨x', y', hxy', e⟩ := arc_of_sub hf gp hxy hsubf
      refine nw ⟨x', y', hxy', ?_⟩
      rw [e]
      rintro _ ⟨t, ht, rfl⟩
      exact hsub ⟨t, h3 ht, rfl⟩
    rcases lt_or_ge s r0 with h | h
    · exact stub s (min u r0) (lt_min hsu h) (Icc_subset_Icc_right (min_le_left _ _))
        fun t ht => Or.inl (ht.2.trans (min_le_right _ _))
    rcases lt_or_ge s r1 with h' | h'
    swap
    · exact stub s u hsu Subset.rfl fun t ht => Or.inr (h'.trans ht.1)
    set m1 := min u r1 with hm1
    have hsm : s < m1 := lt_min hsu h'
    set x := s + (m1 - s) / 3 with hx
    set y := s + 2 * (m1 - s) / 3 with hy
    have b1 : m1 ≤ u := min_le_left _ _
    have b2 : m1 ≤ r1 := min_le_right _ _
    refine mid x y (by rw [hx, hy]; linarith) (Icc_subset_Icc (by rw [hx]; linarith)
      (by rw [hy]; linarith)) fun t ht => ?_
    have t1 := ht.1
    have t2 := ht.2
    rw [hx] at t1
    rw [hy] at t2
    exact ⟨by linarith, by linarith⟩
  refine ⟨g, gp, gA, gC, geq, gin, share a ha na ?_, share c hc nc ?_⟩
  · rintro y (⟨u, -⟩ | ⟨-, v⟩) hy
    · exact absurd hy (up_not_range ha u)
    · exact between3 ha hf hc h1 h2 hy v
  · rintro y (⟨-, u⟩ | ⟨v, -⟩) hy
    · exact absurd hy (down_not_range hc u)
    · exact between3 ha hf hc h1 h2 v hy

/-! ### The ordered pair of lines with the two stubs -/

structure SW (u v : ℝ → ℂ) : Prop where
  U : ProperLine u
  V : ProperLine v
  uv : Above u v
  vu : Above v (ut u 1)
  n1 : ¬Shares u v
  n2 : ¬Shares (ut u 1) v

namespace SW

variable {u v : ℝ → ℂ} (W : SW u v)
include W

theorem uvj (j : ℤ) : Above (ut u j) (ut v j) := above_ut W.uv j

theorem vuj (j : ℤ) : Above (ut v (j - 1)) (ut u j) := by
  have h := above_ut W.vu (j - 1)
  rwa [ut_ut, show 1 + (j - 1) = j by ring] at h

theorem uu {i k : ℤ} (h : i ≤ k) : Above (ut u i) (ut u k) := by
  refine chain (F := fun j => ut u j) (fun j => proper_ut W.U j) (fun j => ?_) h
  refine Above.trans (proper_ut W.U j) (proper_ut W.V j) (W.uvj j) ?_
  have := W.vuj (j + 1)
  rwa [add_sub_cancel_right] at this

theorem vv {i k : ℤ} (h : i ≤ k) : Above (ut v i) (ut v k) := by
  refine chain (F := fun j => ut v j) (fun j => proper_ut W.V j) (fun j => ?_) h
  have h1 := W.vuj (j + 1)
  rw [add_sub_cancel_right] at h1
  exact Above.trans (proper_ut W.V j) (proper_ut W.U (j + 1)) h1 (W.uvj (j + 1))

/-- A point on two neighbouring copies of `v` is on the copy of `u` between them. -/
theorem vv_u {z : ℂ} {j : ℤ} (h1 : z - turn (j - 1) ∈ range v) (h2 : z - turn j ∈ range v) :
    z - turn j ∈ range u :=
  mem_ut.1 (between3 (proper_ut W.V (j - 1)) (proper_ut W.U j) (proper_ut W.V j) (W.vuj j) (W.uvj j)
    (mem_ut.2 h1) (mem_ut.2 h2))

theorem uu_u {z : ℂ} {i k n : ℤ} (hin : i ≤ n) (hnk : n ≤ k) (h1 : z - turn i ∈ range u)
    (h2 : z - turn k ∈ range u) : z - turn n ∈ range u :=
  mem_ut.1 (between3 (proper_ut W.U i) (proper_ut W.U n) (proper_ut W.U k) (W.uu hin) (W.uu hnk)
    (mem_ut.2 h1) (mem_ut.2 h2))

theorem uu_v {z : ℂ} {i k n : ℤ} (hin : i ≤ n) (hnk : n < k) (h1 : z - turn i ∈ range u)
    (h2 : z - turn k ∈ range u) : z - turn n ∈ range v := by
  have a1 : Above (ut u i) (ut v n) :=
    Above.trans (proper_ut W.U i) (proper_ut W.U n) (W.uu hin) (W.uvj n)
  have a2 : Above (ut v n) (ut u k) := by
    have h := W.vuj (n + 1)
    rw [add_sub_cancel_right] at h
    exact Above.trans (proper_ut W.V n) (proper_ut W.U (n + 1)) h (W.uu (by omega))
  exact mem_ut.1 (between3 (proper_ut W.U i) (proper_ut W.V n) (proper_ut W.U k) a1 a2
    (mem_ut.2 h1) (mem_ut.2 h2))

end SW

structure Stubs (u v : ℝ → ℂ) (p q : ℝ) : Prop where
  pq : p < q
  ex : ∀ s ≤ p, ∀ t, q ≤ t → ∀ j : ℤ, u s ≠ u t + turn j
  vp : ∀ j : ℤ, j ≠ 0 → u p - turn j ∉ range u
  vq : ∀ j : ℤ, j ≠ 0 → u q - turn j ∉ range u
  op : ∀ j : ℤ, u p - turn j ∉ range v
  oq : ∀ j : ℤ, u q - turn j ∉ range v

def stubSet (u : ℝ → ℂ) (p q : ℝ) : Set ℂ := u '' (Iic p ∪ Ici q)

def Iset (T S : Set ℂ) (z : ℂ) : Set ℤ :=
  {j | z - turn (j - 1) ∈ T ∧ z - turn j ∈ T ∧ z - turn j ∉ S}

def Jset (R S : Set ℂ) (z : ℂ) : Set ℤ :=
  {j | z - turn (j - 1) ∈ R ∧ z - turn (j + 1) ∈ R ∧ z - turn j ∈ R ∧ z - turn j ∉ S}

def Nice (u : ℝ → ℂ) (p q : ℝ) : Prop :=
  ∀ t ∈ Icc p q, u t - turn 1 ∉ range u ∧ u t - turn (-1) ∉ range u

def mu (v : ℝ → ℂ) (S : Set ℂ) : ℕ := sSup (range fun z => (Iset (range v) S z).ncard)

open scoped Classical in
def lvl (u v : ℝ → ℂ) (p q : ℝ) : ℕ := if Nice u p q then 0 else 1 + mu v (stubSet u p q)

theorem range_split (u : ℝ → ℂ) (p q : ℝ) : range u = stubSet u p q ∪ u '' Icc p q := by
  rw [stubSet, ← image_union, ← image_univ]
  congr 1
  refine (eq_univ_of_forall fun t => ?_).symm
  rcases le_total t p with h | h
  · exact Or.inl (Or.inl h)
  rcases le_total t q with h' | h'
  · exact Or.inr ⟨h, h'⟩
  · exact Or.inl (Or.inr h')

/-! ### Finiteness -/

theorem idx_bound {M : Set ℂ} (hM : IsCompact M) :
    ∃ B : ℝ, ∀ (z : ℂ) (j : ℤ), z - turn j ∈ M → |z.im / fullTurn - (j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := hM.isBounded.exists_norm_le
  refine ⟨C / fullTurn, fun z j h => ?_⟩
  have h1 := (Complex.abs_im_le_norm (z - turn j)).trans (hC _ h)
  rw [Complex.sub_im, turn_im] at h1
  have e : z.im / fullTurn - (j : ℝ) = (z.im - fullTurn * j) / fullTurn := by
    have := fullTurn_pos'.ne'
    field_simp
  rw [e, abs_div, abs_of_pos fullTurn_pos']
  exact div_le_div_of_nonneg_right h1 fullTurn_pos'.le

theorem idx_finite {M : Set ℂ} (hM : IsCompact M) :
    ∃ N : ℕ, ∀ z : ℂ, {j : ℤ | z - turn j ∈ M}.Finite ∧ {j : ℤ | z - turn j ∈ M}.ncard ≤ N := by
  obtain ⟨B, hB⟩ := idx_bound hM
  refine ⟨(⌈2 * B⌉ + 1).toNat, fun z => ?_⟩
  set x := z.im / fullTurn with hx
  have hsub : {j : ℤ | z - turn j ∈ M} ⊆ ↑(Finset.Icc ⌈x - B⌉ ⌊x + B⌋) := fun j hj => by
    have h := abs_le.1 (hB z j hj)
    rw [← hx] at h
    rw [Finset.coe_Icc]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  refine ⟨(Finset.finite_toSet _).subset hsub, (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [ncard_coe_finset, Int.card_Icc]
  refine Int.toNat_le_toNat ?_
  have h1 : (⌊x + B⌋ : ℝ) ≤ x + B := Int.floor_le _
  have h2 : x - B ≤ (⌈x - B⌉ : ℝ) := Int.le_ceil _
  have h3 : (2 * B : ℝ) ≤ ⌈2 * B⌉ := Int.le_ceil _
  have h4 : ((⌊x + B⌋ - ⌈x - B⌉ : ℤ) : ℝ) ≤ ((⌈2 * B⌉ : ℤ) : ℝ) := by push_cast; linarith
  have h5 : ⌊x + B⌋ - ⌈x - B⌉ ≤ ⌈2 * B⌉ := by exact_mod_cast h4
  omega

theorem Iset_mid {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (z : ℂ) :
    Iset (range v) (stubSet u p q) z ⊆ {j : ℤ | z - turn j ∈ u '' Icc p q} := by
  rintro j ⟨h1, h2, h3⟩
  have h := W.vv_u h1 h2
  rw [range_split u p q] at h
  exact h.resolve_left h3

theorem Iset_bdd {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) :
    (∀ z, (Iset (range v) (stubSet u p q) z).Finite) ∧
      BddAbove (range fun z => (Iset (range v) (stubSet u p q) z).ncard) := by
  obtain ⟨N, hN⟩ := idx_finite (isCompact_Icc.image W.U.cont : IsCompact (u '' Icc p q))
  refine ⟨fun z => (hN z).1.subset (Iset_mid W z), N, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (ncard_le_ncard (Iset_mid W z) (hN z).1).trans (hN z).2

theorem le_mu {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (z : ℂ) :
    (Iset (range v) (stubSet u p q) z).ncard ≤ mu v (stubSet u p q) :=
  le_csSup (Iset_bdd W).2 ⟨z, rfl⟩

theorem mu_le {v : ℝ → ℂ} {S : Set ℂ} {k : ℕ} (h : ∀ z, (Iset (range v) S z).ncard ≤ k) :
    mu v S ≤ k := csSup_le (range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact h z)

/-! ### The order of the returns of a point -/

theorem order_lines {u v : ℝ → ℂ} (W : SW u v) {x x' y y' : ℝ} (e1 : u x = u y + turn 1)
    (e2 : u x' = u y' + turn 1) : x ≤ x' ↔ y ≤ y' := by
  have htw : TwoWalls (linePass u) (linePass (ut u 1)) :=
    ⟨linePass_line W.U, linePass_line (proper_ut W.U 1), W.uu (i := 0) (k := 1) zero_le_one |>
      (fun h => by rwa [ut_zero] at h)⟩
  have m : ∀ t, logistic t ∈ Icc (0 : ℝ) 1 := fun t => Ioo_subset_Icc_self (logistic_mem t)
  have e : ∀ s t : ℝ, u s = u t + turn 1 →
      phi (linePass u).pos (logistic s) = phi (linePass (ut u 1)).pos (logistic t) := by
    intro s t h
    rw [phi_of_mem _ (logistic_mem s), phi_of_mem _ (logistic_mem t), logit_logistic,
      logit_logistic]
    exact congrArg dia h
  have := order_ac2 htw (m x) (m x') (m y) (m y') (e x y e1) (e x' y' e2)
  rwa [strictMono_logistic.le_iff_le, strictMono_logistic.le_iff_le] at this

/-- The times at which the copies of `u` pass through one point are monotone in the copy, so a time
of the middle copy lies between the times of the outer ones. -/
theorem time_between {u v : ℝ → ℂ} (W : SW u v) {z : ℂ} {a b : ℤ} {t : ℤ → ℝ}
    (ht : ∀ i, a ≤ i → i ≤ b → u (t i) = z - turn i) {m : ℤ} (ham : a < m) (hmb : m < b) :
    min (t a) (t b) ≤ t m ∧ t m ≤ max (t a) (t b) := by
  have hc : ∀ i, a ≤ i → i + 1 ≤ b → u (t i) = u (t (i + 1)) + turn 1 := by
    intro i h1 h2
    rw [ht i h1 (by omega), ht (i + 1) (by omega) h2, turn_add]
    ring
  have ne : ∀ i, a ≤ i → i + 1 ≤ b → t i ≠ t (i + 1) := by
    intro i h1 h2 h
    have h3 := hc i h1 h2
    rw [← h] at h3
    have h4 : turn 1 = 0 := by linear_combination -h3
    have h5 := congrArg Complex.im h4
    rw [turn_im, Complex.zero_im] at h5
    simp [fullTurn_pos'.ne'] at h5
  have step : ∀ i, a ≤ i → i + 2 ≤ b → (t i ≤ t (i + 1) ↔ t (i + 1) ≤ t (i + 2)) := by
    intro i h1 h2
    have h3 := hc (i + 1) (by omega) (by omega)
    rw [show i + 1 + 1 = i + 2 by ring] at h3
    exact order_lines W (hc i h1 (by omega)) h3
  have all : ∀ i, a ≤ i → i + 1 ≤ b → (t i < t (i + 1) ↔ t a < t (a + 1)) := by
    intro i hi
    induction i, hi using Int.le_induction with
    | base => intro _; exact Iff.rfl
    | succ i hi ih =>
      intro h
      rw [← ih (by omega), show i + 1 + 1 = i + 2 by ring]
      have s := step i hi (by omega)
      have n1 := ne i hi (by omega)
      have n2 := ne (i + 1) (by omega) (by omega)
      rw [show i + 1 + 1 = i + 2 by ring] at n2
      rw [lt_iff_le_and_ne, lt_iff_le_and_ne, s]
      exact ⟨fun h => ⟨h.1, n1⟩, fun h => ⟨h.1, n2⟩⟩
  by_cases hinc : t a < t (a + 1)
  · have mono : ∀ i k, a ≤ i → i ≤ k → k ≤ b → t i ≤ t k := by
      intro i k hai hik
      induction k, hik using Int.le_induction with
      | base => intro _; exact le_rfl
      | succ k hik ih =>
        intro h
        exact (ih (by omega)).trans ((all k (by omega) h).2 hinc).le
    exact ⟨(min_le_left _ _).trans (mono a m le_rfl ham.le hmb.le),
      (mono m b ham.le hmb.le le_rfl).trans (le_max_right _ _)⟩
  · have mono : ∀ i k, a ≤ i → i ≤ k → k ≤ b → t k ≤ t i := by
      intro i k hai hik
      induction k, hik using Int.le_induction with
      | base => intro _; exact le_rfl
      | succ k hik ih =>
        intro h
        refine le_trans (not_lt.1 fun hlt => hinc ?_) (ih (by omega))
        exact (all k (by omega) h).1 hlt
    exact ⟨(min_le_right _ _).trans (mono m b ham.le hmb.le le_rfl),
      (mono a m le_rfl ham.le hmb.le).trans (le_max_left _ _)⟩

/-! ### The count after the first path has been pushed -/

theorem Jset_Iset {u v : ℝ → ℂ} (W : SW u v) (S : Set ℂ) (z : ℂ) :
    Jset (range u) S z ⊆ Iset (range v) S z := by
  rintro j ⟨h1, h2, -, h4⟩
  exact ⟨W.uu_v (i := j - 1) (k := j + 1) le_rfl (by omega) h1 h2,
    W.uu_v (i := j - 1) (k := j + 1) (by omega) (by omega) h1 h2, h4⟩

theorem Jset_card {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (St : Stubs u v p q)
    (hin : ∀ t ∈ Ioo p q, Inner (ut v (-1)) v (u t)) (z : ℂ) :
    (Jset (range u) (stubSet u p q) z).Finite ∧
      (Jset (range u) (stubSet u p q) z).ncard ≤ mu v (stubSet u p q) - 1 := by
  set S := stubSet u p q with hS
  set J := Jset (range u) S z with hJ
  have hsub : J ⊆ Iset (range v) S z := Jset_Iset W S z
  have Ifin : (Iset (range v) S z).Finite := (Iset_bdd (p := p) (q := q) W).1 z
  have Jfin : J.Finite := Ifin.subset hsub
  have hI : (Iset (range v) S z).ncard ≤ mu v S := le_mu W z
  refine ⟨Jfin, ?_⟩
  rcases J.eq_empty_or_nonempty with he | hne
  · rw [he, ncard_empty]; exact Nat.zero_le _
  by_contra hcon
  have heq : J = Iset (range v) S z := eq_of_subset_of_ncard_le hsub (by omega) Ifin
  obtain ⟨j0, hj0, hmin⟩ := exists_min_image J id Jfin hne
  obtain ⟨j1, hj1, hmax⟩ := exists_max_image J id Jfin hne
  have h01 : j0 ≤ j1 := hmin j1 hj1
  -- the two neighbours of the block carry the point on a stub
  have stub : ∀ k : ℤ, z - turn k ∈ range u →
      (z - turn (k - 1) ∈ range v ∨ z - turn k ∈ range v) → k ∉ J → z - turn k ∈ S := by
    intro k hk hv hkJ
    by_contra hkS
    have hk' := hk
    rw [range_split u p q] at hk'
    obtain ⟨t, ht, e⟩ := hk'.resolve_left hkS
    have hto : t ∈ Ioo p q := by
      refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
      · exact hkS (e ▸ ⟨t, Or.inl (le_of_eq h.symm), rfl⟩)
      · exact hkS (e ▸ ⟨t, Or.inr (le_of_eq h.symm), rfl⟩)
    have hboth : z - turn (k - 1) ∈ range v ∧ z - turn k ∈ range v := by
      have em : z - turn k ∈ range (ut v (-1)) ↔ z - turn (k - 1) ∈ range v := by
        rw [mem_ut, show z - turn k - turn (-1) = z - turn (k - 1) by
          rw [sub_eq_add_neg k 1, turn_add]; ring]
      rcases hin t hto with ⟨a, b⟩ | ⟨a, b⟩
      · rw [e] at a b
        rcases hv with hv | hv
        · exact absurd (em.2 hv) (up_not_range (proper_ut W.V (-1)) a)
        · exact absurd hv (down_not_range W.V b)
      · rw [e] at a b
        exact ⟨em.1 a, b⟩
    exact hkJ (heq.symm ▸ ⟨hboth.1, hboth.2, hkS⟩)
  have out0 : j0 - 1 ∉ J := fun h => by
    have : j0 ≤ j0 - 1 := hmin _ h
    omega
  have out1 : j1 + 1 ∉ J := fun h => by
    have : j1 + 1 ≤ j1 := hmax _ h
    omega
  have r0 : z - turn (j0 - 1) ∈ range u := hj0.1
  have r1 : z - turn (j1 + 1) ∈ range u := hj1.2.1
  have s0 : z - turn (j0 - 1) ∈ S := stub _ r0 (Or.inr (hsub hj0).1) out0
  have s1 : z - turn (j1 + 1) ∈ S := stub _ r1
    (Or.inl (by rw [add_sub_cancel_right]; exact (hsub hj1).2.1)) out1
  have all : ∀ i, j0 - 1 ≤ i → i ≤ j1 + 1 → ∃ t, u t = z - turn i := fun i a b =>
    W.uu_u a b r0 r1
  choose! t ht using all
  have stubt : ∀ i, j0 - 1 ≤ i → i ≤ j1 + 1 → z - turn i ∈ S → t i ≤ p ∨ q ≤ t i := by
    intro i a b h
    obtain ⟨s, hs, e⟩ := h
    have : s = t i := W.U.inj (e.trans (ht i a b).symm)
    exact this ▸ hs
  have m := time_between W (t := t) (a := j0 - 1) (b := j1 + 1) ht (m := j0) (by omega) (by omega)
  have j0S : ¬(t j0 ≤ p ∨ q ≤ t j0) := fun h =>
    hj0.2.2.2 ⟨t j0, h, ht j0 (by omega) (by omega)⟩
  have h0 := stubt (j0 - 1) le_rfl (by omega) s0
  have h1 := stubt (j1 + 1) (by omega) le_rfl s1
  have mixed : ∀ s s' (i k : ℤ), s ≤ p → q ≤ s' → u s = z - turn i → u s' = z - turn k → False := by
    intro s s' i k hs hs' e e'
    refine St.ex s hs s' hs' (k - i) ?_
    rw [e, e', turn_sub']; ring
  have e0 := ht (j0 - 1) le_rfl (by omega)
  have e1 := ht (j1 + 1) (by omega) le_rfl
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact j0S (Or.inl (m.2.trans (max_le h0 h1)))
  · exact mixed _ _ _ _ h0 h1 e0 e1
  · exact mixed _ _ _ _ h1 h0 e1 e0
  · exact j0S (Or.inr ((le_min h0 h1).trans m.1))

theorem nice_of_mu {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (St : Stubs u v p q)
    (hin : ∀ t ∈ Ioo p q, Inner (ut v (-1)) v (u t)) (h0 : mu v (stubSet u p q) = 0) :
    Nice u p q := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact h ▸ ⟨St.vp 1 one_ne_zero, St.vp (-1) (by norm_num)⟩
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · exact h' ▸ ⟨St.vq 1 one_ne_zero, St.vq (-1) (by norm_num)⟩
  have hto : t ∈ Ioo p q := ⟨h, h'⟩
  set z := u t with hz
  have z0 : z - turn 0 ∈ range u := by rw [turn_zero, sub_zero]; exact mem_range_self t
  have zS : z - turn 0 ∉ stubSet u p q := by
    rw [turn_zero, sub_zero]
    rintro ⟨s, hs, e⟩
    have : s = t := W.U.inj e
    rcases hs with hs | hs
    · exact absurd (this ▸ hs : t ≤ p) (not_le.2 h)
    · exact absurd (this ▸ hs : q ≤ t) (not_le.2 h')
  have empty : (0 : ℤ) ∉ Iset (range v) (stubSet u p q) z := fun hm => by
    have h1 := le_mu (p := p) (q := q) W z
    rw [h0, Nat.le_zero, ncard_eq_zero ((Iset_bdd (p := p) (q := q) W).1 z)] at h1
    rw [h1] at hm
    exact hm
  have both : z ∈ range v → z - turn (-1) ∈ range v := by
    intro hv
    have em : z ∈ range (ut v (-1)) ↔ z - turn (-1) ∈ range v := mem_ut
    rcases hin t hto with ⟨-, b⟩ | ⟨a, -⟩
    · exact absurd hv (down_not_range W.V b)
    · exact em.1 a
  have fin : z - turn (-1) ∈ range v → z ∈ range v := by
    intro hv
    have em : z ∈ range (ut v (-1)) ↔ z - turn (-1) ∈ range v := mem_ut
    rcases hin t hto with ⟨a, -⟩ | ⟨-, b⟩
    · exact absurd (em.2 hv) (up_not_range (proper_ut W.V (-1)) a)
    · exact b
  have no : z - turn (-1) ∈ range v → z ∈ range v → False := fun a b => by
    refine empty ⟨?_, ?_, zS⟩
    · rwa [zero_sub]
    · rwa [turn_zero, sub_zero]
  constructor
  · intro h1
    have hv : z ∈ range v := by
      have := W.uu_v (z := z) (i := 0) (k := 1) (n := 0) le_rfl zero_lt_one z0 h1
      rwa [turn_zero, sub_zero] at this
    exact no (both hv) hv
  · intro h1
    have hv : z - turn (-1) ∈ range v :=
      W.uu_v (z := z) (i := -1) (k := 0) (n := -1) le_rfl (by norm_num) h1 z0
    exact no hv (fin hv)

/-! ### Stability -/

theorem gen_stab {M : Set ℂ} (hM : IsCompact M) (k : ℕ) (P : ℕ → ℂ → ℤ → Prop)
    (hsh : ∀ n z m j, P n z j → P n (z - turn m) (j - m))
    (hnear : ∀ n z j, P n z j → ∃ y ∈ M, dist (z - turn j) y < 1 / ((n : ℝ) + 1))
    (Q : ℂ → ℤ → Prop)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (zs : ℕ → ℂ) (z : ℂ), Tendsto zs atTop (𝓝 z) →
      ∀ F : Finset ℤ, (∀ n, ∀ j ∈ F, P (φ n) (zs n) j) → ∀ j ∈ F, Q z j)
    (hQ : ∀ (z : ℂ) (F : Finset ℤ), (∀ j ∈ F, Q z j) → F.card ≤ k) :
    ∃ n, ∀ (z : ℂ) (F : Finset ℤ), (∀ j ∈ F, P n z j) → F.card ≤ k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hM.isBounded.exists_norm_le
  set D : ℤ := ⌈(2 * C + 2) / fullTurn⌉ with hD
  have key : ∀ n, ∃ (z : ℂ) (F : Finset ℤ), F.card = k + 1 ∧ (0 : ℤ) ∈ F ∧ F ⊆ Finset.Icc (-D) D ∧
      ‖z‖ ≤ C + 1 ∧ ∀ j ∈ F, P n z j := by
    intro n
    obtain ⟨z, F, hF, hc⟩ := hcon n
    obtain ⟨G, hGF, hG⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    have Gne : G.Nonempty := Finset.card_pos.1 (by omega)
    set m := G.min' Gne with hm
    set G' := G.image (fun j => j - m) with hG'
    have Pz : ∀ j ∈ G', P n (z - turn m) j := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hsh n z m i (hF i (hGF hi))
    have z0 : (0 : ℤ) ∈ G' := Finset.mem_image.2 ⟨m, G.min'_mem Gne, sub_self m⟩
    have one : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have bd : ∀ j ∈ G', ‖z - turn m - turn j‖ ≤ C + 1 := by
      intro j hj
      obtain ⟨y, hy, hd⟩ := hnear n _ j (Pz j hj)
      rw [dist_eq_norm] at hd
      calc ‖z - turn m - turn j‖ = ‖(z - turn m - turn j - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - turn m - turn j - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ C + 1 := by linarith [hC y hy]
    have b0 : ‖z - turn m‖ ≤ C + 1 := by
      have := bd 0 z0
      rwa [turn_zero, sub_zero] at this
    refine ⟨z - turn m, G', ?_, z0, ?_, b0, Pz⟩
    · rw [hG', Finset.card_image_of_injective _ (sub_left_injective)]
      exact hG
    · intro j hj
      have h1 : ‖turn j‖ ≤ 2 * C + 2 := by
        have e : turn j = (z - turn m) - (z - turn m - turn j) := by ring
        rw [e]
        exact (norm_sub_le _ _).trans (by linarith [bd j hj])
      have h2 : |fullTurn * (j : ℝ)| ≤ 2 * C + 2 := by
        have h3 := (Complex.abs_im_le_norm (turn j)).trans h1
        rwa [turn_im] at h3
      rw [abs_mul, abs_of_pos fullTurn_pos'] at h2
      have h4 : |(j : ℝ)| ≤ (2 * C + 2) / fullTurn := by
        rw [le_div_iff₀ fullTurn_pos', mul_comm]; exact h2
      have h5 : |(j : ℝ)| ≤ (D : ℝ) := h4.trans (Int.le_ceil _)
      have h6 : |j| ≤ D := by exact_mod_cast h5
      exact Finset.mem_Icc.2 (abs_le.1 h6)
  choose zs Fs hcard h0 hsub hbd hP using key
  have : ∃ F0 ∈ (Finset.Icc (-D) D).powerset, ∃ᶠ n in atTop, Fs n = F0 := by
    by_contra h
    push Not at h
    have h2 : ∀ᶠ n in atTop, ∀ F0 ∈ (Finset.Icc (-D) D).powerset, Fs n ≠ F0 :=
      (Finset.eventually_all _).2 h
    obtain ⟨n, hn⟩ := h2.exists
    exact hn (Fs n) (Finset.mem_powerset.2 (hsub n)) rfl
  obtain ⟨F0, -, hfr⟩ := this
  obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hfr
  have hball : ∀ n, zs (φ n) ∈ Metric.closedBall (0 : ℂ) (C + 1) := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hbd _
  obtain ⟨z, -, ψ, ψm, hz⟩ := (isCompact_closedBall (0 : ℂ) (C + 1)).tendsto_subseq hball
  have hq := hlim (φ ∘ ψ) (φm.comp ψm) (fun n => zs (φ (ψ n))) z hz F0 (fun n j hj => by
    exact hP _ j ((hφ (ψ n)).symm ▸ hj))
  have := hQ z F0 hq
  have e := hcard (φ 0)
  rw [hφ 0] at e
  omega

theorem lim_mem {M : Set ℂ} (hM : IsClosed M) {φ : ℕ → ℕ} (φm : StrictMono φ) {zs : ℕ → ℂ} {z : ℂ}
    (hz : Tendsto zs atTop (𝓝 z)) (h : ∀ n, ∃ y ∈ M, dist (zs n) y < 1 / ((φ n : ℝ) + 1)) :
    z ∈ M := by
  choose y hy hd using h
  refine hM.mem_of_tendsto (b := atTop) (f := y) ?_ (Eventually.of_forall hy)
  refine hz.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) ?_)
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp φm.tendsto_atTop
  exact this

theorem stab3 {S M : Set ℂ} (hS : IsClosed S) (hM : IsCompact M)
    (he : ∀ e ∈ S, e ∈ M → e - turn 1 ∉ S ∪ M) {k : ℕ}
    (h : ∀ z, (Jset (S ∪ M) S z).Finite ∧ (Jset (S ∪ M) S z).ncard ≤ k) :
    ∃ ε > 0, ∀ R : Set ℂ, R ⊆ S ∪ Metric.thickening ε M → ∀ z, (Jset R S z).ncard ≤ k := by
  set N : ℕ → Set ℂ := fun n => S ∪ Metric.thickening (1 / ((n : ℝ) + 1)) M with hN
  have main := gen_stab hM k (fun n z j => z - turn (j - 1) ∈ N n ∧ z - turn (j + 1) ∈ N n ∧
    z - turn j ∈ N n ∧ z - turn j ∉ S) ?_ ?_ (fun z j => j ∈ Jset (S ∪ M) S z) ?_ ?_
  · obtain ⟨n, hn⟩ := main
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun R hR z => ?_⟩
    have F : ∀ G : Finset ℤ, ↑G ⊆ Jset R S z → G.card ≤ k := fun G hG => by
      refine hn z G fun j hj => ?_
      obtain ⟨a, b, c, d⟩ := hG hj
      exact ⟨hR a, hR b, hR c, d⟩
    by_cases fin : (Jset R S z).Finite
    · rw [ncard_eq_toFinset_card _ fin]
      exact F _ (by simp)
    · rw [Set.Infinite.ncard fin]; exact Nat.zero_le _
  · rintro n z m j ⟨a, b, c, d⟩
    have e : ∀ i : ℤ, z - turn m - turn (i - m) = z - turn i := fun i => by rw [turn_sub']; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show j - m - 1 = (j - 1) - m by ring, e]; exact a
    · rw [show j - m + 1 = (j + 1) - m by ring, e]; exact b
    · rw [e]; exact c
    · rw [e]; exact d
  · rintro n z j ⟨-, -, c, d⟩
    exact Metric.mem_thickening_iff.1 (c.resolve_left d)
  · intro φ φm zs z hz F hF j hj
    have sh : ∀ i : ℤ, Tendsto (fun n => zs n - turn i) atTop (𝓝 (z - turn i)) := fun i =>
      hz.sub_const _
    have mid : z - turn j ∈ M := by
      refine lim_mem hM.isClosed φm (sh j) fun n => ?_
      obtain ⟨-, -, c, d⟩ := hF n j hj
      exact Metric.mem_thickening_iff.1 (c.resolve_left d)
    have side : ∀ i : ℤ, (∀ n, zs n - turn i ∈ N (φ n)) → z - turn i ∈ S ∪ M := by
      intro i hi
      by_cases hfr : ∃ᶠ n in atTop, zs n - turn i ∈ S
      · exact Or.inl (hS.mem_of_frequently_of_tendsto hfr (sh i))
      rw [not_frequently] at hfr
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 hfr
      right
      refine lim_mem hM.isClosed (φ := fun n => φ (n + n0))
        (φm.comp (fun a b h => Nat.add_lt_add_right h n0)) ((tendsto_add_atTop_iff_nat n0).2 (sh i))
        fun n => ?_
      exact Metric.mem_thickening_iff.1 ((hi (n + n0)).resolve_left (hn0 _ (Nat.le_add_left _ _)))
    have r1 : z - turn (j + 1) ∈ S ∪ M := side _ fun n => (hF n j hj).2.1
    refine ⟨side _ fun n => (hF n j hj).1, r1, Or.inr mid, fun hmem => ?_⟩
    refine he _ hmem mid ?_
    rw [turn_add, ← sub_sub] at r1
    exact r1
  · intro z F hF
    have hsub : (F : Set ℤ) ⊆ Jset (S ∪ M) S z := fun j hj => hF j hj
    have := ncard_le_ncard hsub (h z).1
    rw [ncard_coe_finset] at this
    exact this.trans (h z).2

theorem stab1 {T S M : Set ℂ} (hT : IsClosed T) (hM : IsCompact M)
    (he : ∀ e ∈ S, e ∈ M → ∀ j : ℤ, e - turn j ∉ T) {k : ℕ}
    (h : ∀ z (F : Finset ℤ), (∀ j ∈ F, z - turn (j - 1) ∈ T ∧ z - turn j ∈ T ∧ z - turn j ∈ M ∧
      z - turn j ∉ S) → F.card ≤ k) (hS : IsClosed S) :
    ∃ ε > 0, ∀ T' : Set ℂ, ∀ z (F : Finset ℤ), (∀ j ∈ F,
      (z - turn (j - 1) ∈ T' ∧ z - turn j ∈ T' ∧ z - turn j ∈ M ∧ z - turn j ∉ S) ∧
      (∃ y ∈ T, dist (z - turn (j - 1)) y < ε) ∧ ∃ y ∈ T, dist (z - turn j) y < ε) →
      F.card ≤ k := by
  have main := gen_stab hM k (fun n z j => z - turn j ∈ M ∧
    (∃ y ∈ T, dist (z - turn (j - 1)) y < 1 / ((n : ℝ) + 1)) ∧
    ∃ y ∈ T, dist (z - turn j) y < 1 / ((n : ℝ) + 1)) ?_ ?_
    (fun z j => z - turn (j - 1) ∈ T ∧ z - turn j ∈ T ∧ z - turn j ∈ M ∧ z - turn j ∉ S) ?_ h
  · obtain ⟨n, hn⟩ := main
    refine ⟨1 / ((n : ℝ) + 1), by positivity, fun T' z F hF => hn z F fun j hj => ?_⟩
    obtain ⟨⟨-, -, c, -⟩, a, b⟩ := hF j hj
    exact ⟨c, a, b⟩
  · rintro n z m j ⟨c, a, b⟩
    have e : ∀ i : ℤ, z - turn m - turn (i - m) = z - turn i := fun i => by rw [turn_sub']; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact c
    · rw [show j - m - 1 = (j - 1) - m by ring, e]; exact a
    · rw [e]; exact b
  · rintro n z j ⟨c, -, -⟩
    exact ⟨_, c, by rw [dist_self]; positivity⟩
  · intro φ φm zs z hz F hF j hj
    have sh : ∀ i : ℤ, Tendsto (fun n => zs n - turn i) atTop (𝓝 (z - turn i)) := fun i =>
      hz.sub_const _
    have a : z - turn (j - 1) ∈ T := lim_mem hT φm (sh _) fun n => (hF n j hj).2.1
    have b : z - turn j ∈ T := lim_mem hT φm (sh _) fun n => (hF n j hj).2.2
    have c : z - turn j ∈ M := hM.isClosed.mem_of_tendsto (sh j)
      (Eventually.of_forall fun n => (hF n j hj).1)
    refine ⟨a, b, c, fun hmem => he _ hmem c 0 ?_⟩
    rw [turn_zero, sub_zero]; exact b

theorem stab_nice {S M : Set ℂ} (hS : IsClosed S) (hM : IsCompact M) {σ : ℤ}
    (h : ∀ y ∈ M, y - turn σ ∉ S ∪ M) :
    ∃ ε > 0, ∀ y ∈ Metric.thickening ε M, y - turn σ ∉ S ∪ Metric.thickening ε M := by
  by_contra hcon
  push Not at hcon
  have : ∀ n : ℕ, ∃ y ∈ Metric.thickening (1 / ((n : ℝ) + 1)) M,
      y - turn σ ∈ S ∪ Metric.thickening (1 / ((n : ℝ) + 1)) M := fun n =>
    hcon _ (by positivity)
  choose y hy hy' using this
  have hy1 : ∀ n, y n ∈ Metric.cthickening 1 M := fun n => by
    refine Metric.thickening_subset_cthickening_of_le ?_ M (hy n)
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨z, -, ψ, ψm, hz⟩ := (hM.cthickening (r := 1)).tendsto_subseq hy1
  have zM : z ∈ M := lim_mem hM.isClosed ψm hz fun n => Metric.mem_thickening_iff.1 (hy (ψ n))
  have sh := hz.sub_const (turn σ)
  refine h z zM ?_
  by_cases hfr : ∃ᶠ n in atTop, y (ψ n) - turn σ ∈ S
  · exact Or.inl (hS.mem_of_frequently_of_tendsto hfr sh)
  rw [not_frequently] at hfr
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hfr
  right
  refine lim_mem hM.isClosed (φ := fun n => ψ (n + n0))
    (ψm.comp (fun a b h => Nat.add_lt_add_right h n0)) ((tendsto_add_atTop_iff_nat n0).2 sh)
    fun n => ?_
  exact Metric.mem_thickening_iff.1
    ((hy' (ψ (n + n0))).resolve_left (hn0 _ (Nat.le_add_left _ _)))

/-! ### The two pushes -/

theorem push_u {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (St : Stubs u v p q) :
    ∃ u', SW u' v ∧ Stubs u' v p q ∧ EqOn u' u (Iic p ∪ Ici q) ∧
      ∀ t ∈ Ioo p q, Inner (ut v (-1)) v (u' t) := by
  have av : Above (ut v (-1)) u := by
    have h := W.vuj 0
    rwa [zero_sub, ut_zero] at h
  have n2' : ¬Shares u (ut v (-1)) := by
    rintro ⟨s, t, hst, h⟩
    refine W.n2 ⟨s, t, hst, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := mem_ut.1 (h ⟨x, hx, rfl⟩)
    have e : u x - turn (-1) = ut u 1 x := by
      simp only [ut, turn_neg', sub_neg_eq_add]
    rwa [e] at h1
  have off : ∀ r, (∀ j, u r - turn j ∉ range v) → u r ∉ range (ut v (-1)) ∧ u r ∉ range v := by
    intro r h
    refine ⟨fun c => h (-1) (mem_ut.1 c), fun c => h 0 ?_⟩
    rwa [turn_zero, sub_zero]
  obtain ⟨g, gp, gA, gC, geq, gin, ga, gc⟩ := push (proper_ut W.V (-1)) W.V W.U av W.uv St.pq
    (off p St.op).1 (off p St.op).2 (off q St.oq).1 (off q St.oq).2 n2' W.n1
  have W' : SW g v := by
    refine ⟨gp, W.V, gC, ?_, gc, ?_⟩
    · have h := above_ut gA 1
      rwa [ut_ut, show (-1 : ℤ) + 1 = 0 by norm_num, ut_zero] at h
    · rintro ⟨s, t, hst, h⟩
      refine ga ⟨s, t, hst, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      refine mem_ut.2 ?_
      have e : g x - turn (-1) = ut g 1 x := by simp only [ut, turn_neg', sub_neg_eq_add]
      rw [e]
      exact h ⟨x, hx, rfl⟩
  have ep : g p = u p := geq (Or.inl self_mem_Iic)
  have eq' : g q = u q := geq (Or.inr self_mem_Ici)
  -- the translates of an end of a stub are not met by the new middle
  have mid : ∀ r, (∀ j : ℤ, j ≠ 0 → u r - turn j ∉ range u) → (∀ j, u r - turn j ∉ range v) →
      u r ∈ upSet (ut v (-1)) → u r ∈ downSet v → ∀ j : ℤ, j ≠ 0 → u r - turn j ∉ range g := by
    intro r hr ho a b j hj ⟨t, e⟩
    have t' : t ∈ Ioo p q := by
      refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
      · rw [geq (Or.inl h)] at e
        exact hr j hj ⟨t, e⟩
      · rw [geq (Or.inr h)] at e
        exact hr j hj ⟨t, e⟩
    rcases gin t t' with ⟨c, d⟩ | ⟨-, d⟩
    · rw [e] at c d
      refine hj ?_
      have := gap_once (F := fun i => ut v (i - 1))
        (fun i => proper_ut W.V (i - 1)) (fun i k h => W.vv (by omega))
        (fun i k => by rw [ut_ut]; congr 1; ring) (y := u r - turn j) (j := j)
        (by simpa only [zero_sub] using c) (by simpa only [sub_self, ut_zero] using d)
        (by simpa only [zero_sub, sub_add_cancel] using a)
        (by simpa only [sub_self, ut_zero, sub_add_cancel] using b)
      exact this
    · rw [e] at d
      exact ho j d
  have side : ∀ r, (∀ j, u r - turn j ∉ range v) →
      u r ∈ upSet (ut v (-1)) ∧ u r ∈ downSet v := fun r h =>
    ⟨closure_upSet_sub (proper_ut W.V (-1)) (av (mem_range_self r)) (off r h).1,
      closure_downSet_sub W.V (Above.dual W.U W.V W.uv (mem_range_self r)) (off r h).2⟩
  refine ⟨g, W', ⟨St.pq, ?_, ?_, ?_, ?_, ?_⟩, geq, gin⟩
  · intro s hs t ht j
    rw [geq (Or.inl hs), geq (Or.inr ht)]
    exact St.ex s hs t ht j
  · intro j hj
    rw [ep]
    exact mid p St.vp St.op (side p St.op).1 (side p St.op).2 j hj
  · intro j hj
    rw [eq']
    exact mid q St.vq St.oq (side q St.oq).1 (side q St.oq).2 j hj
  · intro j; rw [ep]; exact St.op j
  · intro j; rw [eq']; exact St.oq j

theorem off_both {u v : ℝ → ℂ} (W : SW u v) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, v t ∉ range u ∧ v t ∉ range (ut u 1) := by
  have sub : ∀ (w : ℝ → ℂ), ProperLine w → ¬Shares w v → ∀ x y, x < y →
      ∃ t ∈ Ioo x y, v t ∉ range w := by
    intro w hw n x y hxy
    by_contra h
    push Not at h
    refine n (shares_flip W.V hw ⟨x + (y - x) / 3, x + 2 * (y - x) / 3, by linarith, ?_⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact h t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨t, ht, h⟩ := sub u W.U W.n1 a b hab
  have op : IsOpen (Ioo a b ∩ v ⁻¹' (range u)ᶜ) := by
    refine isOpen_Ioo.inter (IsOpen.preimage W.V.cont ?_)
    have h2 := W.U.sides.2.2.2.1
    rw [← h2]
    exact W.U.sides.1.union W.U.sides.2.1
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 op t ⟨ht, h⟩
  obtain ⟨s, hs, h'⟩ := sub (ut u 1) (proper_ut W.U 1) W.n2 (t - ε) (t + ε) (by linarith)
  have : s ∈ Ioo a b ∩ v ⁻¹' (range u)ᶜ := hε (by
    rw [Real.ball_eq_Ioo]; exact hs)
  exact ⟨s, this.1, this.2, h'⟩

theorem push_v {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (St : Stubs u v p q) :
    ∃ v', SW u v' ∧ Stubs u v' p q ∧
      ∀ z, Iset (range v') (stubSet u p q) z ⊆ Jset (range u) (stubSet u p q) z := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image W.U.cont : IsCompact (u '' Icc p q)).isBounded.exists_norm_le
  have far : ∀ t, t ∈ Icc p q → |(u t).re| ≤ R := fun t ht =>
    (Complex.abs_re_le_norm _).trans (hR _ ⟨t, ht, rfl⟩)
  have vlo : ∀ᶠ t in atBot, (v t).re < -R := by
    filter_upwards [W.V.lo.eventually_lt_atBot (-R)] with t ht using ht
  have vhi : ∀ᶠ t in atTop, R < (v t).re := by
    filter_upwards [W.V.hi.eventually_gt_atTop R] with t ht using ht
  obtain ⟨T1, h1⟩ := eventually_atBot.1 vlo
  obtain ⟨T2, h2⟩ := eventually_atTop.1 vhi
  have R0 : 0 ≤ R := (abs_nonneg _).trans (far p (left_mem_Icc.2 St.pq.le))
  have T12 : T1 < T2 := by
    by_contra h
    have a := h1 T2 (not_lt.1 h)
    have b := h2 T2 le_rfl
    linarith
  obtain ⟨t1, ht1, n10, n11⟩ := off_both W (a := T1 - 1) (b := T1) (by linarith)
  obtain ⟨t2, ht2, n20, n21⟩ := off_both W (a := T2) (b := T2 + 1) (by linarith)
  have t12 : t1 < t2 := by linarith [ht1.2, ht2.1]
  have nc : ¬Shares v (ut u 1) := fun h => W.n2 (shares_flip W.V (proper_ut W.U 1) h)
  have na : ¬Shares v u := fun h => W.n1 (shares_flip W.V W.U h)
  obtain ⟨g, gp, gA, gC, geq, gin, ga, gc⟩ := push W.U (proper_ut W.U 1) W.V W.uv W.vu t12
    n10 n11 n20 n21 na nc
  have W' : SW u g := ⟨W.U, gp, gA, gC, fun h => ga (shares_flip W.U gp h),
    fun h => gc (shares_flip (proper_ut W.U 1) gp h)⟩
  -- the translates of an end of a stub are not met by the new middle
  have mid : ∀ r, (∀ j : ℤ, j ≠ 0 → u r - turn j ∉ range u) → (∀ j, u r - turn j ∉ range v) →
      ∀ j : ℤ, u r - turn j ∉ range g := by
    intro r hr ho j ⟨t, e⟩
    by_cases h : t ∈ Iic t1 ∪ Ici t2
    · rw [geq h] at e
      exact ho j ⟨t, e⟩
    have t' : t ∈ Ioo t1 t2 := ⟨not_le.1 fun c => h (Or.inl c), not_le.1 fun c => h (Or.inr c)⟩
    rcases gin t t' with ⟨c, d⟩ | ⟨c, d⟩
    · rw [e] at c d
      have mem : u r - turn j ∈ range (ut u (-j)) := by
        refine mem_ut.2 ?_
        rw [turn_neg', sub_neg_eq_add, sub_add_cancel]
        exact mem_range_self r
      exact gap_free (F := fun i => ut u i) (fun i => proper_ut W.U i) (fun i k h => W.uu h)
        (by rwa [ut_zero]) d (-j) mem
    · rw [e] at c d
      have c' : u r - turn j ∈ range u := c
      have d' := mem_ut.1 d
      rw [sub_sub, ← turn_add] at d'
      by_cases j0 : j = 0
      · exact hr (j + 1) (by omega) d'
      · exact hr j j0 c'
  refine ⟨g, W', ⟨St.pq, St.ex, St.vp, St.vq, fun j => mid p St.vp St.op j,
    fun j => mid q St.vq St.oq j⟩, fun z j => ?_⟩
  rintro ⟨h1', h2', h3⟩
  have zu : z - turn j ∈ range u := W'.vv_u h1' h2'
  have zM : z - turn j ∈ u '' Icc p q := by
    have := zu
    rw [range_split u p q] at this
    exact this.resolve_left h3
  have zre : |(z - turn j).re| ≤ R := by
    obtain ⟨t, ht, e⟩ := zM
    rw [← e]; exact far t ht
  have eim : ∀ k : ℤ, (z - turn k).re = z.re := fun k => by
    rw [Complex.sub_re, turn_re, sub_zero]
  have old : ∀ (k : ℤ) (t : ℝ), g t = z - turn k → t ∈ Ioo t1 t2 := by
    intro k t e
    have bound := abs_le.1 (eim j ▸ zre)
    refine ⟨not_le.1 fun c => ?_, not_le.1 fun c => ?_⟩
    · rw [geq (Or.inl c)] at e
      have := h1 t (by linarith [ht1.2])
      rw [e, eim] at this
      linarith [bound.1]
    · rw [geq (Or.inr c)] at e
      have := h2 t (by linarith [ht2.1])
      rw [e, eim] at this
      linarith [bound.2]
  obtain ⟨s1, e1⟩ := h1'
  obtain ⟨s2, e2⟩ := h2'
  have i1 := gin s1 (old _ s1 e1)
  have i2 := gin s2 (old _ s2 e2)
  rw [e1] at i1
  rw [e2] at i2
  have shift : z - turn (j - 1) - turn 1 = z - turn j := by
    rw [turn_sub']; ring
  have shift' : z - turn j - turn 1 = z - turn (j + 1) := by
    rw [turn_add]; ring
  refine ⟨?_, ?_, zu, h3⟩
  · rcases i1 with ⟨-, d⟩ | ⟨c, -⟩
    · refine absurd ?_ (down_not_range (proper_ut W.U 1) d)
      exact mem_ut.2 (by rw [shift]; exact zu)
    · exact c
  · rcases i2 with ⟨c, -⟩ | ⟨-, d⟩
    · exact absurd zu (up_not_range W.U c)
    · have := mem_ut.1 d
      rwa [shift'] at this

/-! ### The step -/

theorem level_drop {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (St : Stubs u v p q) (hn : ¬Nice u p q) :
    ∃ u', SW u' v ∧ Stubs u' v p q ∧ EqOn u' u (Iic p ∪ Ici q) ∧ ∃ ε > 0,
      ∀ (w x : ℝ → ℂ) (p1 q1 : ℝ), SW w x → Stubs w x p1 q1 →
        stubSet w p1 q1 = stubSet u p q → w '' Icc p1 q1 ⊆ Metric.thickening ε (u' '' Icc p q) →
        ∃ x', SW w x' ∧ Stubs w x' p1 q1 ∧ ∃ η > 0, ∀ x2 : ℝ → ℂ, SW w x2 →
          (∀ y ∈ range x2, (∃ t ∈ Icc p1 q1, |y.re| ≤ |(w t).re|) → ∃ y' ∈ range x', dist y y' < η) →
          lvl w x2 p1 q1 < lvl u v p q := by
  obtain ⟨u', W', St', heq, hin⟩ := push_u W St
  set S := stubSet u p q with hS
  have hS' : stubSet u' p q = S := by
    rw [hS]; exact image_congr heq
  set M := u' '' Icc p q with hM
  have Mc : IsCompact M := isCompact_Icc.image W'.U.cont
  have Sc : IsClosed S := by
    rw [← hS']
    exact ((proper_map W'.U).isClosedMap _ (isClosed_Iic.union isClosed_Ici))
  have hR : range u' = S ∪ M := by rw [← hS']; exact range_split u' p q
  have ends : ∀ e ∈ S, e ∈ M → e = u' p ∨ e = u' q := by
    intro e he heM
    rw [← hS'] at he
    obtain ⟨s, hs, es⟩ := he
    obtain ⟨t, ht, et⟩ := heM
    have : s = t := W'.U.inj (es.trans et.symm)
    subst this
    rcases hs with hs | hs
    · exact Or.inl (by rw [← es, le_antisymm hs ht.1])
    · exact Or.inr (by rw [← es, le_antisymm ht.2 hs])
  have lvl0 : lvl u v p q = 1 + mu v S := if_neg hn
  refine ⟨u', W', St', heq, ?_⟩
  by_cases h0 : mu v S = 0
  · -- the new first path is nice, and so are its neighbours
    have nice : Nice u' p q := nice_of_mu W' St' hin (hS' ▸ h0)
    have both : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∃ ε > 0, ∀ y ∈ Metric.thickening ε M,
        y - turn σ ∉ S ∪ Metric.thickening ε M := by
      intro σ hσ
      refine stab_nice Sc Mc fun y hy => ?_
      obtain ⟨t, ht, rfl⟩ := hy
      rw [← hR]
      rcases hσ with rfl | rfl
      exacts [(nice t ht).1, (nice t ht).2]
    obtain ⟨ε1, e1, H1⟩ := both 1 (Or.inl rfl)
    obtain ⟨ε2, e2, H2⟩ := both (-1) (Or.inr rfl)
    refine ⟨min ε1 ε2, lt_min e1 e2, fun w x p1 q1 Ww Sw hs hm => ?_⟩
    refine ⟨x, Ww, Sw, 1, one_pos, fun x2 _ _ => ?_⟩
    have wn : Nice w p1 q1 := by
      intro t ht
      have m1 : w t ∈ Metric.thickening ε1 M :=
        Metric.thickening_mono (min_le_left _ _) M (hm ⟨t, ht, rfl⟩)
      have m2 : w t ∈ Metric.thickening ε2 M :=
        Metric.thickening_mono (min_le_right _ _) M (hm ⟨t, ht, rfl⟩)
      have sub : ∀ ε, min ε1 ε2 ≤ ε → range w ⊆ S ∪ Metric.thickening ε M := by
        intro ε hε
        rw [range_split w p1 q1, hs]
        exact union_subset_union_right _ (hm.trans (Metric.thickening_mono hε M))
      exact ⟨fun c => H1 _ m1 (sub _ (min_le_left _ _) c),
        fun c => H2 _ m2 (sub _ (min_le_right _ _) c)⟩
    have : lvl w x2 p1 q1 = 0 := if_pos wn
    omega
  · have J : ∀ z, (Jset (S ∪ M) S z).Finite ∧ (Jset (S ∪ M) S z).ncard ≤ mu v S - 1 := by
      intro z
      rw [← hR, ← hS']
      exact Jset_card W' St' hin z
    obtain ⟨ε, e0, H⟩ := stab3 Sc Mc (fun e he heM => by
      rw [← hR]
      rcases ends e he heM with rfl | rfl
      exacts [St'.vp 1 one_ne_zero, St'.vq 1 one_ne_zero]) J
    refine ⟨ε, e0, fun w x p1 q1 Ww Sw hs hm => ?_⟩
    obtain ⟨x', W2, S2, sub⟩ := push_v Ww Sw
    have Mw : IsCompact (w '' Icc p1 q1) := isCompact_Icc.image Ww.U.cont
    have rw' : range w ⊆ S ∪ Metric.thickening ε M := by
      rw [range_split w p1 q1, hs]; exact union_subset_union_right _ hm
    have count : ∀ z (F : Finset ℤ), (∀ j ∈ F, z - turn (j - 1) ∈ range x' ∧
        z - turn j ∈ range x' ∧ z - turn j ∈ w '' Icc p1 q1 ∧ z - turn j ∉ S) →
        F.card ≤ mu v S - 1 := by
      intro z F hF
      have h1 : (F : Set ℤ) ⊆ Jset (range w) S z := fun j hj => by
        obtain ⟨a, b, -, d⟩ := hF j hj
        rw [← hs]
        exact sub z ⟨a, b, hs ▸ d⟩
      have fin : (Jset (range w) S z).Finite := by
        obtain ⟨N, hN⟩ := idx_finite Mw
        refine (hN z).1.subset fun j hj => ?_
        have c := hj.2.2.1
        rw [range_split w p1 q1, hs] at c
        exact c.resolve_left hj.2.2.2
      have := ncard_le_ncard h1 fin
      rw [ncard_coe_finset] at this
      exact this.trans (H _ rw' z)
    have ends' : ∀ e ∈ S, e ∈ w '' Icc p1 q1 → ∀ j : ℤ, e - turn j ∉ range x' := by
      intro e he heM j
      rw [← hs] at he
      obtain ⟨s, hs', es⟩ := he
      obtain ⟨t, ht, et⟩ := heM
      have : s = t := Ww.U.inj (es.trans et.symm)
      subst this
      rcases hs' with h | h
      · rw [← es, le_antisymm h ht.1]; exact S2.op j
      · rw [← es, le_antisymm ht.2 h]; exact S2.oq j
    have Tc : IsClosed (range x') := (proper_map W2.V).isClosedMap.isClosed_range
    obtain ⟨η, η0, G⟩ := stab1 Tc Mw ends' count Sc
    refine ⟨x', W2, S2, min η 1, lt_min η0 one_pos, fun x2 W3 near => ?_⟩
    have le : mu x2 S ≤ mu v S - 1 := by
      refine mu_le fun z => ?_
      have fin : (Iset (range x2) S z).Finite := by
        rw [← hs]; exact (Iset_bdd W3).1 z
      rw [ncard_eq_toFinset_card _ fin]
      refine G (range x2) z _ fun j hj => ?_
      rw [Set.Finite.mem_toFinset] at hj
      obtain ⟨a, b, c⟩ := hj
      have zM : z - turn j ∈ w '' Icc p1 q1 := by
        have h := Iset_mid (p := p1) (q := q1) W3 z (show j ∈ Iset (range x2) (stubSet w p1 q1) z
          from ⟨a, b, hs.symm ▸ c⟩)
        exact h
      have close : ∀ k : ℤ, z - turn k ∈ range x2 → ∃ y ∈ range x', dist (z - turn k) y < η := by
        intro k hk
        obtain ⟨t, ht, e⟩ := zM
        obtain ⟨y, hy, hd⟩ := near _ hk ⟨t, ht, le_of_eq (by
          rw [e, Complex.sub_re, Complex.sub_re, turn_re, turn_re])⟩
        exact ⟨y, hy, hd.trans_le (min_le_left _ _)⟩
      exact ⟨⟨a, b, zM, c⟩, close _ a, close _ b⟩
    have : lvl w x2 p1 q1 ≤ 1 + mu x2 S := by
      unfold lvl
      split
      · exact Nat.zero_le _
      · rw [hs]
    omega

end IGBlueprint.Lib.N77_4
