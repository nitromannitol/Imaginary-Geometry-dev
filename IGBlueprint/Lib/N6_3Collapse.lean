import IGBlueprint.Lib.N6_3Interval

/-!
# Node 6.3: collapsing the left marks of an interval

IG.tex 1953-1962 ("Change one piece at a time [...] applies successively"). Every left mark of a
ready word in `[a, b]` (with `b < 0`, `a` itself a left mark, and the other marks at positive
distance from `[a, b]`) is moved to `a` by marching the largest mark onto the next one
(`N6_3Interval.equiv_march`), until one remains.

* `collapseL w a b`: the left entries in `[a, b]` moved to `a`;
* `equiv_collapse`: the chord law of `w` and of `collapseL w a b` are equivalent on curves
  missing the strip over `[a, b]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3Collapse
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N6_3Interval

/-- Move every left entry in `[a, b]` to `a`. -/
def collapseL (w : Word) (a b : ℝ) : Word :=
  ⟨w.left.map fun e => (if a ≤ e.1 ∧ e.1 ≤ b then a else e.1, e.2), w.right⟩

/-- The left marks of `w` in `[a, b]`. -/
def inMarks (w : Word) (a b : ℝ) : Finset ℝ :=
  (w.left.map Prod.fst).toFinset.filter fun t => a ≤ t ∧ t ≤ b

theorem mem_inMarks {w : Word} {a b t : ℝ} :
    t ∈ inMarks w a b ↔ (∃ e ∈ w.left, e.1 = t) ∧ a ≤ t ∧ t ≤ b := by
  simp only [inMarks, Finset.mem_filter, List.mem_toFinset, List.mem_map]

theorem collapseL_moveL (w : Word) {a b x z : ℝ} (hx : a ≤ x ∧ x ≤ b) (hz : a ≤ z ∧ z ≤ b) :
    collapseL (moveL w x z) a b = collapseL w a b := by
  show (⟨(w.left.map _).map _, w.right⟩ : Word) = ⟨w.left.map _, w.right⟩
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  dsimp only [Function.comp_apply]
  by_cases hex : e.1 = x
  · have hx' : a ≤ e.1 ∧ e.1 ≤ b := by rw [hex]; exact hx
    rw [ite_eq_left hex, ite_eq_left hz, ite_eq_left hx']
  · rw [ite_eq_right hex]

theorem collapseL_self (w : Word) {a b : ℝ} (h : ∀ t ∈ inMarks w a b, t = a) :
    collapseL w a b = w := by
  show (⟨w.left.map _, w.right⟩ : Word) = ⟨w.left, w.right⟩
  congr 1
  conv_rhs => rw [← List.map_id w.left]
  refine List.map_congr_left fun e he => ?_
  by_cases hin : a ≤ e.1 ∧ e.1 ≤ b
  · rw [ite_eq_left hin, ← h e.1 (mem_inMarks.2 ⟨⟨e, he, rfl⟩, hin⟩)]
    rfl
  · rw [ite_eq_right hin]
    rfl

theorem marks_finite (w : Word) : w.marks.Finite := by
  refine (((Set.finite_range w.xL).union (Set.finite_range w.xR)).insert 0).subset ?_
  intro t ht
  rcases mem_marks.1 ht with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem exists_gap_below {T : Set ℝ} (hT : T.Finite) (z : ℝ) :
    ∃ g > 0, ∀ t ∈ T, t < z → t < z - g := by
  have hT' : {t ∈ T | t < z}.Finite := hT.subset fun t ht => ht.1
  obtain ⟨m, hmz, hm⟩ : ∃ m, m < z ∧ ∀ t ∈ T, t < z → t ≤ m := by
    rcases hT'.toFinset.eq_empty_or_nonempty with h | h
    · refine ⟨z - 1, by linarith, fun t ht htz => ?_⟩
      have h1 := hT'.mem_toFinset.2 ⟨ht, htz⟩
      rw [h] at h1
      simp at h1
    · exact ⟨hT'.toFinset.max' h, (hT'.mem_toFinset.1 (hT'.toFinset.max'_mem h)).2,
        fun t ht htz => hT'.toFinset.le_max' t (hT'.mem_toFinset.2 ⟨ht, htz⟩)⟩
  exact ⟨(z - m) / 2, by linarith, fun t ht htz => by have := hm t ht htz; linarith⟩

theorem exists_gap_above {T : Set ℝ} (hT : T.Finite) (x : ℝ) :
    ∃ g > 0, ∀ t ∈ T, x < t → x + g < t := by
  have hT' : {t ∈ T | x < t}.Finite := hT.subset fun t ht => ht.1
  obtain ⟨m, hmx, hm⟩ : ∃ m, x < m ∧ ∀ t ∈ T, x < t → m ≤ t := by
    rcases hT'.toFinset.eq_empty_or_nonempty with h | h
    · refine ⟨x + 1, by linarith, fun t ht hxt => ?_⟩
      have h1 := hT'.mem_toFinset.2 ⟨ht, hxt⟩
      rw [h] at h1
      simp at h1
    · exact ⟨hT'.toFinset.min' h, (hT'.mem_toFinset.1 (hT'.toFinset.min'_mem h)).2,
        fun t ht hxt => hT'.toFinset.min'_le t (hT'.mem_toFinset.2 ⟨ht, hxt⟩)⟩
  exact ⟨(m - x) / 2, by linarith, fun t ht hxt => by have := hm t ht hxt; linarith⟩

theorem strip_mono {a b z x ε : ℝ} (haz : a ≤ z) (hxb : x ≤ b) :
    Strip z x ε ⊆ Strip a b ε :=
  fun _ ⟨hp, hne, t, ht, hd⟩ => ⟨hp, hne, t, ⟨haz.trans ht.1, ht.2.trans hxb⟩, hd⟩

theorem mem_inMarks_of {w : Word} (hw : w.ordered) {a b t : ℝ} (hb : b < 0)
    (ht : t ∈ w.marks) (h1 : a ≤ t) (h2 : t ≤ b) : t ∈ inMarks w a b := by
  refine mem_inMarks.2 ⟨?_, h1, h2⟩
  rcases mem_marks.1 ht with h | h | h
  · exact absurd h (by linarith)
  · obtain ⟨c, hc⟩ := mem_range_xL.1 h
    exact ⟨(t, c), hc, rfl⟩
  · obtain ⟨i, rfl⟩ := h
    exact absurd (hw.2.2.2 i) (by linarith)

theorem inMarks_moveL_subset (w : Word) {a b x z : ℝ} (hz : z ∈ inMarks w a b) (hzx : z ≠ x) :
    inMarks (moveL w x z) a b ⊆ (inMarks w a b).erase x := by
  intro t ht
  obtain ⟨⟨e', he', he't⟩, h1, h2⟩ := mem_inMarks.1 ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  by_cases hex : e.1 = x
  · have : z = t := by
      have h3 : (if e.1 = x then z else e.1) = t := he't
      rwa [ite_eq_left hex] at h3
    rw [← this]
    exact Finset.mem_erase.2 ⟨hzx, hz⟩
  · have h3 : (if e.1 = x then z else e.1) = t := he't
    rw [ite_eq_right hex] at h3
    refine Finset.mem_erase.2 ⟨?_, mem_inMarks.2 ⟨⟨e, he, h3⟩, h1, h2⟩⟩
    rw [← h3]
    exact hex

/-- **Collapsing the left marks of an interval** keeps the chord law up to equivalence on curves
missing the strip over the interval. -/
theorem equiv_collapse {k : ℝ}
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {a b ε g : ℝ} (hb : b < 0) (hε : 0 < ε) (hg : 0 < g) :
    ∀ (n : ℕ) (w : Word), w.ready → (inMarks w a b).card = n →
      (∀ t ∈ w.marks, t < a - g ∨ (a ≤ t ∧ t ≤ b) ∨ b + g < t) → a ∈ inMarks w a b →
      Equivalent ((chordal k w).restrict (MissS (Strip a b ε)))
        ((chordal k (collapseL w a b)).restrict (MissS (Strip a b ε))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn hsep ha
  by_cases hall : ∀ t ∈ inMarks w a b, t = a
  · rw [collapseL_self w hall]
    exact equiv_refl _
  obtain ⟨t₀, ht₀'⟩ := not_forall.1 hall
  obtain ⟨ht₀, ht₀a⟩ := not_imp.1 ht₀'
  have hFne : (inMarks w a b).Nonempty := ⟨a, ha⟩
  set x := (inMarks w a b).max' hFne with hxdef
  have hx : x ∈ inMarks w a b := Finset.max'_mem _ hFne
  have hxI := (mem_inMarks.1 hx).2
  have ht₀I := (mem_inMarks.1 ht₀).2
  have hax : a < x :=
    lt_of_lt_of_le (lt_of_le_of_ne ht₀I.1 (Ne.symm ht₀a)) (Finset.le_max' _ t₀ ht₀)
  have ha' : a ∈ (inMarks w a b).erase x := Finset.mem_erase.2 ⟨hax.ne, ha⟩
  set z := ((inMarks w a b).erase x).max' ⟨a, ha'⟩ with hzdef
  have hz' : z ∈ (inMarks w a b).erase x := Finset.max'_mem _ _
  have hz : z ∈ inMarks w a b := Finset.mem_of_mem_erase hz'
  have hzne : z ≠ x := Finset.ne_of_mem_erase hz'
  have hzI := (mem_inMarks.1 hz).2
  have hzx : z < x := lt_of_le_of_ne (Finset.le_max' _ z hz) hzne
  have haz : a ≤ z := Finset.le_max' _ a ha'
  have hx0 : x < 0 := hxI.2.trans_lt hb
  have hmk : ∀ t ∈ w.marks, t ≤ z ∨ x ≤ t := by
    intro t ht
    rcases hsep t ht with h | h | h
    · left
      linarith
    · have htF := mem_inMarks_of hw.1 hb ht h.1 h.2
      by_cases htx : t = x
      · right
        rw [htx]
      · left
        exact Finset.le_max' _ t (Finset.mem_erase.2 ⟨htx, htF⟩)
    · right
      linarith
  obtain ⟨g₁, hg₁, hlo⟩ := exists_gap_below (marks_finite w) z
  obtain ⟨g₂, hg₂, hhi⟩ := exists_gap_above (marks_finite w) x
  have hmarch := equiv_march hcomp hw hzx hx0 hε (lt_min hg₁ hg₂) hmk
    (fun t ht htz => by have := hlo t ht htz; linarith [min_le_left g₁ g₂])
    (fun t ht hxt => by have := hhi t ht hxt; linarith [min_le_right g₁ g₂])
  have hsub : MissS (Strip a b ε) ⊆ MissS (Strip z x ε) :=
    fun c hc => Disjoint.mono_right (strip_mono haz hxI.2) hc
  have hgapw : ∀ e ∈ w.left, e.1 ≤ z ∨ x ≤ e.1 := fun e he => hmk e.1 (mem_marks_of_left he)
  have hw₁ : (moveL w x z).ready := ready_moveL hw hx0 (hzx.trans hx0) hzx.le hgapw
  have hcard : (inMarks (moveL w x z) a b).card < n := by
    rw [← hn]
    exact lt_of_le_of_lt (Finset.card_le_card (inMarks_moveL_subset w hz hzne))
      (Finset.card_erase_lt_of_mem hx)
  have hsep₁ : ∀ t ∈ (moveL w x z).marks, t < a - g ∨ (a ≤ t ∧ t ≤ b) ∨ b + g < t := by
    intro t ht
    rcases mem_marks_moveL ht with h | rfl
    · exact hsep t h
    · exact Or.inr (Or.inl hzI)
  have ha₁ : a ∈ inMarks (moveL w x z) a b := by
    obtain ⟨⟨e, he, hea⟩, haI⟩ := mem_inMarks.1 ha
    refine mem_inMarks.2 ⟨⟨(if e.1 = x then z else e.1, e.2), List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩, haI⟩
    show (if e.1 = x then z else e.1) = a
    rw [ite_eq_right (by rw [hea]; exact hax.ne)]
    exact hea
  have ih' := ih _ hcard (moveL w x z) hw₁ rfl hsep₁ ha₁
  rw [collapseL_moveL w hxI hzI] at ih'
  exact equiv_trans (equiv_restrict_mono hsub hmarch) ih'

end IGBlueprint.Lib.N6_3Collapse
