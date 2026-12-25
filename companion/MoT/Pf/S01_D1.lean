import MoT.Pf.S01_D0

/-!
# The relation of a good pair

The boundary of the rectangle is a class. Two other points are related when they lie on one
    vertical, or
when both reach one horizontal segment, directly or along their vertical. Hence two related points
    are
joined in at most three steps, and the relation is closed, being made of compositions of closed
    relations
on a compact space.
-/

open Set MoT.Top

namespace MoT.Pf.S01_D1

variable {T : ℝ} {x y : ℝ → ℝ} {C : ℝ}

theorem mem_vert {p : ℝ × ℝ} {t : ℝ} :
    p ∈ vert x y C t ↔ p.1 = t ∧ x t ≤ p.2 ∧ p.2 ≤ C - y t := Iff.rfl

theorem mem_hseg {p : ℝ × ℝ} {a b h : ℝ} : p ∈ hseg a b h ↔ (a ≤ p.1 ∧ p.1 ≤ b) ∧ p.2 = h :=
  Iff.rfl

/-- A horizontal segment below `x` or above `C - y`. -/
def Horiz (T : ℝ) (x y : ℝ → ℝ) (C a b h : ℝ) : Prop := LowerHoriz T x a b h ∨ UpperHoriz T y C a b
    h

/-- `p` reaches the segment, directly or along its vertical. -/
def Meets (x y : ℝ → ℝ) (C a b h : ℝ) (p : ℝ × ℝ) : Prop :=
  p ∈ hseg a b h ∨ ∃ t ∈ Icc a b, p ∈ vert x y C t ∧ (t, h) ∈ vert x y C t

/-- One vertical, or one horizontal segment reached by both. -/
def Class (T : ℝ) (x y : ℝ → ℝ) (C : ℝ) (p q : ℝ × ℝ) : Prop :=
  (∃ t ∈ Icc 0 T, p ∈ vert x y C t ∧ q ∈ vert x y C t) ∨
    ∃ a b h, Horiz T x y C a b h ∧ Meets x y C a b h p ∧ Meets x y C a b h q

theorem x_nonneg (h : GoodPair T x y) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ x t := by
  rcases ht.1.lt_or_eq with h0 | h0
  · rcases ht.2.lt_or_eq with h1 | h1
    · exact (h.xpos t ⟨h0, h1⟩).le
    · exact h1 ▸ h.xT.ge
  · exact h0 ▸ h.x0.ge

theorem y_nonneg (h : GoodPair T x y) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ y t := by
  rcases ht.1.lt_or_eq with h0 | h0
  · rcases ht.2.lt_or_eq with h1 | h1
    · exact (h.ypos t ⟨h0, h1⟩).le
    · exact h1 ▸ h.yT.ge
  · exact h0 ▸ h.y0.ge

theorem vert_subset (h : GoodPair T x y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    vert x y C t ⊆ Rect T C := by
  rintro p ⟨hp1, hp2⟩
  obtain rfl : p.1 = t := hp1
  exact ⟨ht, (x_nonneg h ht).trans hp2.1, hp2.2.trans (sub_le_self _ (y_nonneg h ht))⟩

theorem joined_symm {p q : ℝ × ℝ} (hpq : Joined T x y C p q) : Joined T x y C q p := by
  rcases hpq with ⟨t, ht, hp, hq⟩ | ⟨a, b, k, hH, hp, hq⟩
  exacts [Or.inl ⟨t, ht, hq, hp⟩, Or.inr ⟨a, b, k, hH, hq, hp⟩]

theorem joined_refl {p : ℝ × ℝ} (hp : p ∈ Rect T C) : Joined T x y C p p := by
  obtain ⟨h1, h2⟩ := hp
  have hpt : p ∈ hseg p.1 p.1 p.2 := ⟨⟨le_rfl, le_rfl⟩, rfl⟩
  have hone : ∀ u ∈ Icc p.1 p.1, u = p.1 := fun u hu => le_antisymm hu.2 hu.1
  by_cases hx : p.2 < x p.1
  · refine Or.inr ⟨p.1, p.1, p.2, Or.inl ⟨h1.1, le_rfl, h1.2, h2.1, fun u hu => ?_⟩, hpt, hpt⟩
    exact hone u hu ▸ hx.le
  by_cases hy : C - y p.1 < p.2
  · refine Or.inr ⟨p.1, p.1, p.2, Or.inr ⟨h1.1, le_rfl, h1.2, h2.2, fun u hu => ?_⟩, hpt, hpt⟩
    exact hone u hu ▸ hy.le
  have hv : p ∈ vert x y C p.1 := ⟨rfl, not_lt.1 hx, not_lt.1 hy⟩
  exact Or.inl ⟨p.1, h1, hv, hv⟩

theorem seg_subset {a b h : ℝ} (hH : Horiz T x y C a b h) : Icc a b ⊆ Icc 0 T := by
  rcases hH with ⟨ha, -, hb, -⟩ | ⟨ha, -, hb, -⟩ <;> exact Icc_subset_Icc ha hb

/-- A point which reaches a segment is at most one step from a point of the segment. -/
theorem exists_joined_of_meets (hgp : GoodPair T x y) {a b h : ℝ} (hH : Horiz T x y C a b h)
    {p : ℝ × ℝ} (hp : p ∈ Rect T C) (hm : Meets x y C a b h p) :
    ∃ r ∈ Rect T C, r ∈ hseg a b h ∧ Joined T x y C p r := by
  rcases hm with hm | ⟨t, ht, hpv, hv⟩
  · exact ⟨p, hp, hm, joined_refl hp⟩
  · have htT := seg_subset hH ht
    exact ⟨(t, h), vert_subset hgp htT hv, ⟨ht, rfl⟩, Or.inl ⟨t, htT, hpv, hv⟩⟩

theorem chain_of_class (hgp : GoodPair T x y) {p q : ℝ × ℝ} (hp : p ∈ Rect T C) (hq : q ∈ Rect T C)
    (hc : Class T x y C p q) : ∃ r ∈ Rect T C, ∃ s ∈ Rect T C,
      Joined T x y C p r ∧ Joined T x y C r s ∧ Joined T x y C s q := by
  rcases hc with hv | ⟨a, b, k, hH, hmp, hmq⟩
  · exact ⟨p, hp, p, hp, joined_refl hp, joined_refl hp, Or.inl hv⟩
  · obtain ⟨r, hr, hrs, hpr⟩ := exists_joined_of_meets hgp hH hp hmp
    obtain ⟨s, hs, hss, hqs⟩ := exists_joined_of_meets hgp hH hq hmq
    exact ⟨r, hr, s, hs, hpr, Or.inr ⟨a, b, k, hH, hrs, hss⟩, joined_symm hqs⟩

theorem mem_bdry {p : ℝ × ℝ} :
    p ∈ bdryRect T C ↔ p ∈ Rect T C ∧ (p.1 = 0 ∨ p.1 = T ∨ p.2 = 0 ∨ p.2 = C) := Iff.rfl

/-- No step leads from the boundary to another point. -/
theorem bdry_of_joined (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) {p q : ℝ × ℝ}
    (hq : q ∈ Rect T C) (hpq : Joined T x y C p q) (hp : p ∈ bdryRect T C) : q ∈ bdryRect T C := by
  refine ⟨hq, ?_⟩
  obtain ⟨⟨hp1, -⟩, hb⟩ := hp
  rcases hpq with ⟨t, ht, ⟨hpt, hpv⟩, ⟨hqt, -⟩⟩ | ⟨a, b, k, hH, ⟨hpa, hpk⟩, ⟨-, hqk⟩⟩
  · obtain rfl : p.1 = t := hpt
    have hqp : q.1 = p.1 := hqt
    rcases hb with hb | hb | hb | hb
    · exact Or.inl (hqp.trans hb)
    · exact Or.inr (Or.inl (hqp.trans hb))
    all_goals
      rcases ht.1.lt_or_eq with h0 | h0
      swap
      · exact Or.inl (hqp.trans h0.symm)
      rcases ht.2.lt_or_eq with h1 | h1
      swap
      · exact Or.inr (Or.inl (hqp.trans h1))
      have hx := h.xpos _ ⟨h0, h1⟩
      have hy := h.ypos _ ⟨h0, h1⟩
      linarith [hpv.1, hpv.2]
  · have hpk' : p.2 = k := hpk
    have hqk' : q.2 = k := hqk
    have hpT : p.1 ∈ Icc 0 T := hp1
    have hlt := hC _ hpT
    have hxn := x_nonneg h hpT
    have hyn := y_nonneg h hpT
    -- on the sides `x` and `y` vanish
    have hside : p.1 = 0 ∨ p.1 = T → x p.1 = 0 ∧ y p.1 = 0 := by
      rintro (e | e) <;> rw [e]
      exacts [⟨h.x0, h.y0⟩, ⟨h.xT, h.yT⟩]
    have key : k = 0 ∨ k = C := by
      rcases hH with ⟨-, -, -, hk0, hx⟩ | ⟨-, -, -, hkC, hy⟩
      · have h1 := hx _ hpa
        rcases hb with hb | hb | hb | hb
        · exact Or.inl (le_antisymm (h1.trans (hside (Or.inl hb)).1.le) hk0)
        · exact Or.inl (le_antisymm (h1.trans (hside (Or.inr hb)).1.le) hk0)
        · exact Or.inl (hpk'.symm.trans hb)
        · exfalso
          linarith
      · have h1 := hy _ hpa
        rcases hb with hb | hb | hb | hb
        · exact Or.inr (le_antisymm hkC (by linarith [(hside (Or.inl hb)).2]))
        · exact Or.inr (le_antisymm hkC (by linarith [(hside (Or.inr hb)).2]))
        · exfalso
          linarith
        · exact Or.inr (hpk'.symm.trans hb)
    rcases key with e | e
    exacts [Or.inr (Or.inr (Or.inl (hqk'.trans e))), Or.inr (Or.inr (Or.inr (hqk'.trans e)))]

theorem class_symm {p q : ℝ × ℝ} (hc : Class T x y C p q) : Class T x y C q p := by
  rcases hc with ⟨t, ht, hp, hq⟩ | ⟨a, b, k, hH, hp, hq⟩
  exacts [Or.inl ⟨t, ht, hq, hp⟩, Or.inr ⟨a, b, k, hH, hq, hp⟩]

theorem class_of_joined {p q : ℝ × ℝ} (hpq : Joined T x y C p q) : Class T x y C p q := by
  rcases hpq with hv | ⟨a, b, k, hH, hp, hq⟩
  exacts [Or.inl hv, Or.inr ⟨a, b, k, hH, Or.inl hp, Or.inl hq⟩]

/-- Two horizontal segments with a common point lie in one. -/
theorem exists_union (hC : ∀ t ∈ Icc 0 T, x t + y t < C) {a b h a' b' h' : ℝ} {q : ℝ × ℝ}
    (hH : Horiz T x y C a b h) (hH' : Horiz T x y C a' b' h') (hq : q ∈ hseg a b h)
    (hq' : q ∈ hseg a' b' h') :
    ∃ c d, Horiz T x y C c d h ∧ Icc a b ⊆ Icc c d ∧ Icc a' b' ⊆ Icc c d ∧ h' = h := by
  obtain ⟨hqa, hqk : q.2 = h⟩ := hq
  obtain ⟨hqa', hqk' : q.2 = h'⟩ := hq'
  obtain rfl : h' = h := hqk'.symm.trans hqk
  have hlt := hC _ (seg_subset hH hqa)
  have hcov : ∀ u ∈ Icc (min a a') (max b b'), u ∈ Icc a b ∨ u ∈ Icc a' b' := by
    intro u hu
    rcases le_total u q.1 with h1 | h1
    · rcases min_le_iff.1 hu.1 with h2 | h2
      exacts [Or.inl ⟨h2, h1.trans hqa.2⟩, Or.inr ⟨h2, h1.trans hqa'.2⟩]
    · rcases le_max_iff.1 hu.2 with h2 | h2
      exacts [Or.inl ⟨hqa.1.trans h1, h2⟩, Or.inr ⟨hqa'.1.trans h1, h2⟩]
  have hle : min a a' ≤ max b b' :=
    (min_le_left _ _).trans ((hqa.1.trans hqa.2).trans (le_max_left _ _))
  refine ⟨min a a', max b b', ?_, Icc_subset_Icc (min_le_left _ _) (le_max_left _ _),
    Icc_subset_Icc (min_le_right _ _) (le_max_right _ _), rfl⟩
  rcases hH with ⟨ha, -, hb, h0, hx⟩ | ⟨ha, -, hb, h0, hy⟩ <;>
    rcases hH' with ⟨ha', -, hb', h0', hx'⟩ | ⟨ha', -, hb', h0', hy'⟩
  · exact Or.inl ⟨le_min ha ha', hle, max_le hb hb', h0, fun u hu =>
      (hcov u hu).elim (hx u) (hx' u)⟩
  · exfalso
    linarith [hx _ hqa, hy' _ hqa']
  · exfalso
    linarith [hy _ hqa, hx' _ hqa']
  · exact Or.inr ⟨le_min ha ha', hle, max_le hb hb', h0, fun u hu =>
      (hcov u hu).elim (hy u) (hy' u)⟩

theorem meets_mono {a b c d h : ℝ} (hsub : Icc a b ⊆ Icc c d) {p : ℝ × ℝ}
    (hm : Meets x y C a b h p) : Meets x y C c d h p := by
  rcases hm with ⟨hp, hk⟩ | ⟨t, ht, hv⟩
  exacts [Or.inl ⟨hsub hp, hk⟩, Or.inr ⟨t, hsub ht, hv⟩]

/-- A point not on the boundary is related to no more than its class. -/
theorem class_trans (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) {p q r : ℝ × ℝ}
    (hq : q ∈ Rect T C) (hqb : q ∉ bdryRect T C) (hpq : Class T x y C p q)
    (hqr : Class T x y C q r) : Class T x y C p r := by
  -- a vertical step before a segment can be absorbed
  have absorb : ∀ p r : ℝ × ℝ, (∃ t ∈ Icc 0 T, p ∈ vert x y C t ∧ q ∈ vert x y C t) →
      (∃ a b k, Horiz T x y C a b k ∧ Meets x y C a b k q ∧ Meets x y C a b k r) →
      Class T x y C p r := by
    rintro p r ⟨t, -, hpv, hqv⟩ ⟨a, b, k, hH, hmq, hmr⟩
    refine Or.inr ⟨a, b, k, hH, Or.inr ?_, hmr⟩
    have hqt : q.1 = t := hqv.1
    rcases hmq with ⟨hqa, hqk : q.2 = k⟩ | ⟨s, hs, hqs, hsk⟩
    · refine ⟨t, hqt ▸ hqa, hpv, ?_⟩
      have : (t, k) = q := Prod.ext hqt.symm hqk.symm
      exact this ▸ hqv
    · obtain rfl : s = t := hqs.1.symm.trans hqt
      exact ⟨s, hs, hpv, hsk⟩
  rcases hpq with hv | hsq
  · rcases hqr with ⟨s, hs, hqs, hrs⟩ | hsr
    · obtain ⟨t, ht, hpv, hqv⟩ := hv
      obtain rfl : t = s := hqv.1.symm.trans hqs.1
      exact Or.inl ⟨t, ht, hpv, hrs⟩
    · exact absorb p r hv hsr
  rcases hqr with ⟨s, hs, hqs, hrs⟩ | hsr
  · obtain ⟨a, b, k, hH, hmp, hmq⟩ := hsq
    exact class_symm (absorb r p ⟨s, hs, hrs, hqs⟩ ⟨a, b, k, hH, hmq, hmp⟩)
  obtain ⟨a, b, k, hH, hmp, hmq⟩ := hsq
  obtain ⟨a', b', k', hH', hmq', hmr⟩ := hsr
  have join : q ∈ hseg a b k → q ∈ hseg a' b' k' → Class T x y C p r := by
    intro h1 h2
    obtain ⟨c, d, hH'', hs1, hs2, e⟩ := exists_union hC hH hH' h1 h2
    exact Or.inr ⟨c, d, k, hH'', meets_mono hs1 hmp, e ▸ meets_mono hs2 hmr⟩
  set t := q.1 with ht
  have htT : t ∈ Icc 0 T := hq.1
  by_cases hqv : q ∈ vert x y C t
  swap
  · have direct : ∀ a b k, Meets x y C a b k q → q ∈ hseg a b k := by
      rintro a b k (hm | ⟨s, -, hqs, -⟩)
      · exact hm
      · obtain rfl : t = s := hqs.1
        exact absurd hqs hqv
    exact join (direct _ _ _ hmq) (direct _ _ _ hmq')
  -- both segments meet the vertical of `q`
  have onv : ∀ a b k, Meets x y C a b k q → t ∈ Icc a b ∧ (t, k) ∈ vert x y C t := by
    rintro a b k (⟨hqa, hqk : q.2 = k⟩ | ⟨s, hs, hqs, hsk⟩)
    · refine ⟨hqa, ?_⟩
      have : (t, k) = q := Prod.ext ht hqk.symm
      exact this.symm ▸ hqv
    · obtain rfl : t = s := hqs.1
      exact ⟨hs, hsk⟩
  obtain ⟨hta, htk⟩ := onv _ _ _ hmq
  obtain ⟨hta', htk'⟩ := onv _ _ _ hmq'
  -- the end of the vertical which a segment meets
  have ends : ∀ a b k, Horiz T x y C a b k → t ∈ Icc a b → (t, k) ∈ vert x y C t →
      (LowerHoriz T x a b k ∧ k = x t) ∨ (UpperHoriz T y C a b k ∧ k = C - y t) := by
    rintro a b k (hL | hU) hta htk
    · exact Or.inl ⟨hL, le_antisymm (hL.2.2.2.2 t hta) htk.2.1⟩
    · exact Or.inr ⟨hU, le_antisymm htk.2.2 (hU.2.2.2.2 t hta)⟩
  have same : k = k' → Class T x y C p r := by
    intro e
    have h1 : (t, k) ∈ hseg a b k := ⟨hta, rfl⟩
    have h2 : (t, k) ∈ hseg a' b' k' := ⟨hta', e⟩
    obtain ⟨c, d, hH'', hs1, hs2, -⟩ := exists_union hC hH hH' h1 h2
    exact Or.inr ⟨c, d, k, hH'', meets_mono hs1 hmp, e.symm ▸ meets_mono hs2 hmr⟩
  -- a segment of one point can be dropped
  have short : ∀ p r : ℝ × ℝ, ∀ a b k a' b' k', ¬ a < b → t ∈ Icc a b → Meets x y C a b k p →
      (t, k) ∈ vert x y C t → Horiz T x y C a' b' k' → t ∈ Icc a' b' → (t, k') ∈ vert x y C t →
      Meets x y C a' b' k' r → Class T x y C p r := by
    intro p r a b k a' b' k' hab hta hmp htk hH' hta' htk' hmr
    have hone : ∀ s ∈ Icc a b, s = t := fun s hs => le_antisymm
      (hs.2.trans ((not_lt.1 hab).trans hta.1)) (hta.2.trans ((not_lt.1 hab).trans hs.1))
    have hpv : p ∈ vert x y C t := by
      rcases hmp with ⟨hpa, hpk : p.2 = k⟩ | ⟨s, hs, hps, -⟩
      · have : p = (t, k) := Prod.ext (hone _ hpa) hpk
        exact this.symm ▸ htk
      · exact hone s hs ▸ hps
    exact Or.inr ⟨a', b', k', hH', Or.inr ⟨t, hta', hpv, htk'⟩, hmr⟩
  have interior : t ∈ Ioo 0 T := by
    refine ⟨lt_of_le_of_ne htT.1 fun e => hqb ⟨hq, Or.inl e.symm⟩,
      lt_of_le_of_ne htT.2 fun e => hqb ⟨hq, Or.inr (Or.inl e)⟩⟩
  have two : ∀ a b k a' b' k', LowerHoriz T x a b k → k = x t → t ∈ Icc a b →
      UpperHoriz T y C a' b' k' → k' = C - y t → t ∈ Icc a' b' → a < b → a' < b' → False := by
    intro a b k a' b' k' hL e hta hU e' hta' hab hab'
    exact (MoT.Pf.S01_D0.GoodPair.lemma_1_2 h hC).1 t interior
      ⟨⟨a, b, k, hab, hL, hta, e.symm⟩, ⟨a', b', k', hab', hU, hta', e'.symm⟩⟩
  rcases ends a b k hH hta htk with ⟨hL, e⟩ | ⟨hU, e⟩ <;>
    rcases ends a' b' k' hH' hta' htk' with ⟨hL', e'⟩ | ⟨hU', e'⟩
  · exact same (e.trans e'.symm)
  · by_cases hab : a < b
    · by_cases hab' : a' < b'
      · exact (two _ _ _ _ _ _ hL e hta hU' e' hta' hab hab').elim
      · exact class_symm (short r p _ _ _ _ _ _ hab' hta' hmr htk' hH hta htk hmp)
    · exact short p r _ _ _ _ _ _ hab hta hmp htk hH' hta' htk' hmr
  · by_cases hab : a < b
    · by_cases hab' : a' < b'
      · exact (two _ _ _ _ _ _ hL' e' hta' hU e hta hab' hab).elim
      · exact class_symm (short r p _ _ _ _ _ _ hab' hta' hmr htk' hH hta htk hmp)
    · exact short p r _ _ _ _ _ _ hab hta hmp htk hH' hta' htk' hmr
  · exact same (e.trans e'.symm)

/-- Any two points of the boundary are joined in three steps. -/
theorem chain_bdry (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) {p q : ℝ × ℝ}
    (hp : p ∈ bdryRect T C) (hq : q ∈ bdryRect T C) : ∃ r ∈ Rect T C, ∃ s ∈ Rect T C,
      Joined T x y C p r ∧ Joined T x y C r s ∧ Joined T x y C s q := by
  have hT := h.pos.le
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hTT : T ∈ Icc 0 T := right_mem_Icc.2 hT
  have hC0 : 0 < C := by
    have := hC 0 h0T
    rwa [h.x0, h.y0, add_zero] at this
  -- the four sides
  have left : ∀ k ∈ Icc 0 C, ((0 : ℝ), k) ∈ vert x y C 0 := fun k hk =>
    ⟨rfl, h.x0.le.trans hk.1, by rw [h.y0, sub_zero]; exact hk.2⟩
  have right : ∀ k ∈ Icc 0 C, (T, k) ∈ vert x y C T := fun k hk =>
    ⟨rfl, h.xT.le.trans hk.1, by rw [h.yT, sub_zero]; exact hk.2⟩
  have bottom : Horiz T x y C 0 T 0 :=
    Or.inl ⟨le_rfl, hT, le_rfl, le_rfl, fun u hu => x_nonneg h hu⟩
  have top : Horiz T x y C 0 T C :=
    Or.inr ⟨le_rfl, hT, le_rfl, le_rfl, fun u hu => sub_le_self _ (y_nonneg h hu)⟩
  have h0C : (0 : ℝ) ∈ Icc 0 C := left_mem_Icc.2 hC0.le
  have hCC : C ∈ Icc 0 C := right_mem_Icc.2 hC0.le
  -- each boundary point reaches the bottom or the top
  have mb : ∀ p ∈ bdryRect T C, Meets x y C 0 T 0 p ∨ (p.2 = C ∧ p.1 ∈ Icc 0 T) := by
    rintro p ⟨⟨h1, h2⟩, hb | hb | hb | hb⟩
    · exact Or.inl (Or.inr ⟨0, h0T, (Prod.ext hb rfl : p = (0, p.2)) ▸ left _ h2, left 0 h0C⟩)
    · exact Or.inl (Or.inr ⟨T, hTT, (Prod.ext hb rfl : p = (T, p.2)) ▸ right _ h2, right 0 h0C⟩)
    · exact Or.inl (Or.inl ⟨h1, hb⟩)
    · exact Or.inr ⟨hb, h1⟩
  have mt : ∀ p ∈ bdryRect T C, Meets x y C 0 T C p ∨ (p.2 = 0 ∧ p.1 ∈ Icc 0 T) := by
    rintro p ⟨⟨h1, h2⟩, hb | hb | hb | hb⟩
    · exact Or.inl (Or.inr ⟨0, h0T, (Prod.ext hb rfl : p = (0, p.2)) ▸ left _ h2, left C hCC⟩)
    · exact Or.inl (Or.inr ⟨T, hTT, (Prod.ext hb rfl : p = (T, p.2)) ▸ right _ h2, right C hCC⟩)
    · exact Or.inr ⟨hb, h1⟩
    · exact Or.inl (Or.inl ⟨h1, hb⟩)
  rcases mb p hp with hpb | ⟨hpC, hp1⟩
  · rcases mb q hq with hqb | ⟨hqC, hq1⟩
    · exact chain_of_class h hp.1 hq.1 (Or.inr ⟨0, T, 0, bottom, hpb, hqb⟩)
    rcases mt p hp with hpt | ⟨hp0, hp1⟩
    · exact chain_of_class h hp.1 hq.1 (Or.inr ⟨0, T, C, top, hpt, Or.inl ⟨hq1, hqC⟩⟩)
    -- from the bottom to the top, along the left side
    have e0 : ((0 : ℝ), (0 : ℝ)) ∈ Rect T C := ⟨h0T, h0C⟩
    have e1 : ((0 : ℝ), C) ∈ Rect T C := ⟨h0T, hCC⟩
    exact ⟨(0, 0), e0, (0, C), e1, Or.inr ⟨0, T, 0, bottom, ⟨hp1, hp0⟩, h0T, rfl⟩,
      Or.inl ⟨0, h0T, left 0 h0C, left C hCC⟩, Or.inr ⟨0, T, C, top, ⟨h0T, rfl⟩, hq1, hqC⟩⟩
  · rcases mt q hq with hqt | ⟨hq0, hq1⟩
    · exact chain_of_class h hp.1 hq.1 (Or.inr ⟨0, T, C, top, Or.inl ⟨hp1, hpC⟩, hqt⟩)
    have e0 : ((0 : ℝ), (0 : ℝ)) ∈ Rect T C := ⟨h0T, h0C⟩
    have e1 : ((0 : ℝ), C) ∈ Rect T C := ⟨h0T, hCC⟩
    exact ⟨(0, C), e1, (0, 0), e0, Or.inr ⟨0, T, C, top, ⟨hp1, hpC⟩, h0T, rfl⟩,
      Or.inl ⟨0, h0T, left C hCC, left 0 h0C⟩, Or.inr ⟨0, T, 0, bottom, ⟨h0T, rfl⟩, hq1, hq0⟩⟩

/-- **D1.** The relation is: both on the boundary, or joined in at most three steps; hence it is
closed. -/
theorem GoodPair.rel_iff (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) (p q : Rect T C) :
    matingSetoid T x y C p q ↔ (p.1 ∈ bdryRect T C ∧ q.1 ∈ bdryRect T C) ∨
      ∃ r s : Rect T C, Joined T x y C p r ∧ Joined T x y C r s ∧ Joined T x y C s q := by
  have lift : ∀ p q : Rect T C, (∃ r ∈ Rect T C, ∃ s ∈ Rect T C,
      Joined T x y C p r ∧ Joined T x y C r s ∧ Joined T x y C s q) →
      ∃ r s : Rect T C, Joined T x y C p r ∧ Joined T x y C r s ∧ Joined T x y C s q := by
    rintro p q ⟨r, hr, s, hs, h1⟩
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, h1⟩
  constructor
  · intro hpq
    set E : Rect T C → Rect T C → Prop := fun p q =>
      (p.1 ∈ bdryRect T C ∧ q.1 ∈ bdryRect T C) ∨
        (p.1 ∉ bdryRect T C ∧ q.1 ∉ bdryRect T C ∧ Class T x y C p q) with hE
    have hequiv : Equivalence E := by
      refine ⟨fun p => ?_, fun {p q} h1 => ?_, fun {p q r} h1 h2 => ?_⟩
      · by_cases hp : p.1 ∈ bdryRect T C
        exacts [Or.inl ⟨hp, hp⟩, Or.inr ⟨hp, hp, class_of_joined (joined_refl p.2)⟩]
      · rcases h1 with ⟨a, b⟩ | ⟨a, b, c⟩
        exacts [Or.inl ⟨b, a⟩, Or.inr ⟨b, a, class_symm c⟩]
      · rcases h1 with ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases h2 with ⟨d, e⟩ | ⟨d, e, f⟩
        exacts [Or.inl ⟨a, e⟩, absurd b d, absurd d b,
          Or.inr ⟨a, e, class_trans h hC q.2 b c f⟩]
    have hstep : ∀ p q : Rect T C, Joined T x y C p q → E p q := by
      intro p q hj
      by_cases hp : p.1 ∈ bdryRect T C
      · exact Or.inl ⟨hp, bdry_of_joined h hC q.2 hj hp⟩
      · exact Or.inr ⟨hp, fun hq => hp (bdry_of_joined h hC p.2 (joined_symm hj) hq),
          class_of_joined hj⟩
    have hE' : E p q := by
      have : Relation.EqvGen E p q := Relation.EqvGen.mono hstep p q hpq
      exact hequiv.eqvGen_iff.1 this
    rcases hE' with hb | ⟨-, -, hc⟩
    exacts [Or.inl hb, Or.inr (lift p q (chain_of_class h p.2 q.2 hc))]
  · have three : ∀ p q : Rect T C,
        (∃ r s : Rect T C, Joined T x y C p r ∧ Joined T x y C r s ∧ Joined T x y C s q) →
        matingSetoid T x y C p q := by
      rintro p q ⟨r, s, h1, h2, h3⟩
      exact .trans _ _ _ (.rel _ _ h1) (.trans _ _ _ (.rel _ _ h2) (.rel _ _ h3))
    rintro (⟨hp, hq⟩ | hc)
    exacts [three p q (lift p q (chain_bdry h hC hp hq)), three p q hc]

/-- The relation of one step is closed. -/
theorem isClosed_joined (h : GoodPair T x y) :
    IsClosed {p : Rect T C × Rect T C | Joined T x y C p.1 p.2} := by
  have hxc : Continuous fun p : Rect T C => x p.1.1 :=
    h.contx.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p => p.2.1
  have hyc : Continuous fun p : Rect T C => y p.1.1 :=
    h.conty.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p => p.2.1
  have c1 : Continuous fun p : Rect T C => p.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun p : Rect T C => p.1.2 := continuous_snd.comp continuous_subtype_val
  have hmem : ∀ (p q : Rect T C) (l : unitInterval),
      (1 - (l : ℝ)) * p.1.1 + l * q.1.1 ∈ Icc 0 T := fun p q l =>
    convex_Icc 0 T p.2.1 q.2.1 (sub_nonneg.2 l.2.2) l.2.1 (sub_add_cancel _ _)
  have hcomb : ∀ l : unitInterval, Continuous fun p : Rect T C × Rect T C =>
      (1 - (l : ℝ)) * p.1.1.1 + l * p.2.1.1 := fun l =>
    (continuous_const.mul (c1.comp continuous_fst)).add
      (continuous_const.mul (c1.comp continuous_snd))
  -- the points between two times
  have hseg_iff : ∀ (p q : Rect T C) (P : ℝ → Prop),
      (∀ u ∈ uIcc p.1.1 q.1.1, P u) ↔ ∀ l : unitInterval, P ((1 - (l : ℝ)) * p.1.1 + l * q.1.1) :=
          by
    intro p q P
    rw [← segment_eq_uIcc, segment_eq_image]
    exact ⟨fun H l => H _ ⟨l, l.2, rfl⟩, fun H u ⟨l, hl, e⟩ => e ▸ H ⟨l, hl⟩⟩
  have hset : {p : Rect T C × Rect T C | Joined T x y C p.1 p.2} =
      {p | p.1.1.1 = p.2.1.1 ∧ x p.1.1.1 ≤ p.1.1.2 ∧ p.1.1.2 ≤ C - y p.1.1.1 ∧
          x p.2.1.1 ≤ p.2.1.2 ∧ p.2.1.2 ≤ C - y p.2.1.1} ∪
      ({p | p.1.1.2 = p.2.1.2 ∧ ∀ u ∈ uIcc p.1.1.1 p.2.1.1, p.1.1.2 ≤ x u} ∪
        {p | p.1.1.2 = p.2.1.2 ∧ ∀ u ∈ uIcc p.1.1.1 p.2.1.1, C - y u ≤ p.1.1.2}) := by
    ext ⟨p, q⟩
    have hsub : uIcc p.1.1 q.1.1 ⊆ Icc 0 T := uIcc_subset_Icc p.2.1 q.2.1
    constructor
    · rintro (⟨t, ht, ⟨hp, hpv⟩, ⟨hq, hqv⟩⟩ | ⟨a, b, k, hH, ⟨hpa, hpk⟩, ⟨hqa, hqk⟩⟩)
      · obtain rfl : p.1.1 = t := hp
        have e : q.1.1 = p.1.1 := hq
        exact Or.inl ⟨e.symm, hpv.1, hpv.2, e.symm ▸ hqv.1, e.symm ▸ hqv.2⟩
      · have e : p.1.2 = q.1.2 := hpk.trans (Eq.symm hqk)
        have hu : uIcc p.1.1 q.1.1 ⊆ Icc a b := uIcc_subset_Icc hpa hqa
        have hpk' : p.1.2 = k := hpk
        rcases hH with ⟨-, -, -, -, hx⟩ | ⟨-, -, -, -, hy⟩
        exacts [Or.inr (Or.inl ⟨e, fun u h' => hpk'.symm ▸ hx u (hu h')⟩),
          Or.inr (Or.inr ⟨e, fun u h' => hpk'.symm ▸ hy u (hu h')⟩)]
    · rintro (⟨e, h1, h2, h3, h4⟩ | ⟨e, hx⟩ | ⟨e, hy⟩)
      · exact Or.inl ⟨p.1.1, p.2.1, ⟨rfl, h1, h2⟩, e.symm, by rw [e]; exact h3, by rw [e]; exact h4⟩
      · refine Or.inr ⟨min p.1.1 q.1.1, max p.1.1 q.1.1, p.1.2, Or.inl ⟨(hsub ⟨le_rfl,
          min_le_max⟩).1,
          min_le_max, (hsub ⟨min_le_max, le_rfl⟩).2, p.2.2.1, hx⟩,
          ⟨⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩, ⟨⟨min_le_right _ _, le_max_right _ _⟩, e.symm⟩⟩
      · refine Or.inr ⟨min p.1.1 q.1.1, max p.1.1 q.1.1, p.1.2, Or.inr ⟨(hsub ⟨le_rfl,
          min_le_max⟩).1,
          min_le_max, (hsub ⟨min_le_max, le_rfl⟩).2, p.2.2.2, hy⟩,
          ⟨⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩, ⟨⟨min_le_right _ _, le_max_right _ _⟩, e.symm⟩⟩
  rw [hset]
  have e1 := c1.comp (continuous_fst (X := Rect T C) (Y := Rect T C))
  have e2 := c1.comp (continuous_snd (X := Rect T C) (Y := Rect T C))
  have f1 := c2.comp (continuous_fst (X := Rect T C) (Y := Rect T C))
  have f2 := c2.comp (continuous_snd (X := Rect T C) (Y := Rect T C))
  have x1 := hxc.comp (continuous_fst (X := Rect T C) (Y := Rect T C))
  have x2 := hxc.comp (continuous_snd (X := Rect T C) (Y := Rect T C))
  have y1 := hyc.comp (continuous_fst (X := Rect T C) (Y := Rect T C))
  have y2 := hyc.comp (continuous_snd (X := Rect T C) (Y := Rect T C))
  refine IsClosed.union ?_ (IsClosed.union ?_ ?_)
  · exact (isClosed_eq e1 e2).inter ((isClosed_le x1 f1).inter
      ((isClosed_le f1 (continuous_const.sub y1)).inter
        ((isClosed_le x2 f2).inter (isClosed_le f2 (continuous_const.sub y2)))))
  · refine (isClosed_eq f1 f2).inter (?_ : IsClosed {p : Rect T C × Rect T C |
      ∀ u ∈ uIcc p.1.1.1 p.2.1.1, p.1.1.2 ≤ x u})
    rw [show {p : Rect T C × Rect T C | ∀ u ∈ uIcc p.1.1.1 p.2.1.1, p.1.1.2 ≤ x u} =
        ⋂ l : unitInterval, {p | p.1.1.2 ≤ x ((1 - (l : ℝ)) * p.1.1.1 + l * p.2.1.1)} from by
      ext p
      rw [mem_iInter]
      exact hseg_iff p.1 p.2 _]
    exact isClosed_iInter fun l => isClosed_le f1
      (h.contx.comp_continuous (hcomb l) fun p => hmem p.1 p.2 l)
  · refine (isClosed_eq f1 f2).inter (?_ : IsClosed {p : Rect T C × Rect T C |
      ∀ u ∈ uIcc p.1.1.1 p.2.1.1, C - y u ≤ p.1.1.2})
    rw [show {p : Rect T C × Rect T C | ∀ u ∈ uIcc p.1.1.1 p.2.1.1, C - y u ≤ p.1.1.2} =
        ⋂ l : unitInterval, {p | C - y ((1 - (l : ℝ)) * p.1.1.1 + l * p.2.1.1) ≤ p.1.1.2} from by
      ext p
      rw [mem_iInter]
      exact hseg_iff p.1 p.2 _]
    exact isClosed_iInter fun l => isClosed_le
      (continuous_const.sub (h.conty.comp_continuous (hcomb l) fun p => hmem p.1 p.2 l)) f1

theorem GoodPair.isClosed_rel (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) :
    IsClosed {p : Rect T C × Rect T C | matingSetoid T x y C p.1 p.2} := by
  have : CompactSpace (Rect T C) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hJ := isClosed_joined (C := C) h
  -- compositions of closed relations on a compact space
  have comp : ∀ R S : Set (Rect T C × Rect T C), IsClosed R → IsClosed S →
      IsClosed {p : Rect T C × Rect T C | ∃ r, (p.1, r) ∈ R ∧ (r, p.2) ∈ S} := by
    intro R S hR hS
    have : {p : Rect T C × Rect T C | ∃ r, (p.1, r) ∈ R ∧ (r, p.2) ∈ S} =
        Prod.fst '' {z : (Rect T C × Rect T C) × Rect T C | (z.1.1, z.2) ∈ R ∧ (z.2, z.1.2) ∈ S} :=
            by
      ext p
      exact ⟨fun ⟨r, hr⟩ => ⟨(p, r), hr, rfl⟩, fun ⟨⟨_, r⟩, hr, e⟩ => e ▸ ⟨r, hr⟩⟩
    rw [this]
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.inter ?_ ?_)
    · exact hR.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact hS.preimage (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hB : IsClosed {p : Rect T C | p.1 ∈ bdryRect T C} := by
    have c1 : Continuous fun p : Rect T C => p.1.1 := continuous_fst.comp continuous_subtype_val
    have c2 : Continuous fun p : Rect T C => p.1.2 := continuous_snd.comp continuous_subtype_val
    have : {p : Rect T C | p.1 ∈ bdryRect T C} =
        {p | p.1.1 = 0} ∪ ({p | p.1.1 = T} ∪ ({p | p.1.2 = 0} ∪ {p | p.1.2 = C})) := by
      ext p
      exact ⟨fun hp => hp.2, fun hp => ⟨p.2, hp⟩⟩
    rw [this]
    exact (isClosed_eq c1 continuous_const).union ((isClosed_eq c1 continuous_const).union
      ((isClosed_eq c2 continuous_const).union (isClosed_eq c2 continuous_const)))
  have h3 := comp _ _ hJ (comp _ _ hJ hJ)
  have hset : {p : Rect T C × Rect T C | matingSetoid T x y C p.1 p.2} =
      ({p | p.1.1 ∈ bdryRect T C} ∩ {p | p.2.1 ∈ bdryRect T C}) ∪
      {p | ∃ r, (p.1, r) ∈ {p : Rect T C × Rect T C | Joined T x y C p.1 p.2} ∧
        (r, p.2) ∈ {p : Rect T C × Rect T C | ∃ s,
          (p.1, s) ∈ {p : Rect T C × Rect T C | Joined T x y C p.1 p.2} ∧
          (s, p.2) ∈ {p : Rect T C × Rect T C | Joined T x y C p.1 p.2}}} := by
    ext ⟨p, q⟩
    refine (GoodPair.rel_iff h hC p q).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨r, s, h1, h2, h3⟩
      exact ⟨r, h1, s, h2, h3⟩
    · rintro ⟨r, h1, s, h2, h3⟩
      exact ⟨r, s, h1, h2, h3⟩
  rw [hset]
  exact ((hB.preimage continuous_fst).inter (hB.preimage continuous_snd)).union h3

end MoT.Pf.S01_D1
