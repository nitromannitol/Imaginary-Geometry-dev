import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N29_5FinCurve

/-!
# Node 48.4: the closed lenses between two lines

`Str a c`: the line `c` is above `a` and below the next sheet of `a`, and they share no arc. `Cof`: the cell of a lens. The parameter
intervals of the lenses are the components of the complement of the contacts, on both lines (`gap_a`, `gap_c`, `same_dom`), and two closed
lenses have only contacts in common (`meet`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- **Two lines with lenses between them.** -/
structure Str (a c : Passage) : Prop where
  la : ProperLine a.pos
  lc : ProperLine c.pos
  h1 : Below a.pos c.pos
  h2 : Below c.pos (deck 1 ∘ a.pos)
  na : ∀ u v : ℝ, u < v → ¬ a.pos '' Icc u v ⊆ range c.pos
  nc : ∀ u v : ℝ, u < v → ¬ c.pos '' Icc u v ⊆ range a.pos

/-- The cell of a lens. -/
structure Cof (a c : Passage) (l : Lens) (s₀ s₁ t₀ t₁ : ℝ) : Prop where
  cell : Cell a.pos c.pos s₀ s₁ t₀ t₁
  en : l.entry = pt (lineArc a.pos s₀)
  ex : l.exit = pt (lineArc a.pos s₁)
  room : l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)

/-- The contacts, on the parameter interval of the first line. -/
def Con (a c : Passage) : Set ℝ := {s ∈ Icc (0:ℝ) 1 | lineArc a.pos s ∈ lineArc c.pos '' Icc 0 1}

variable {a c : Passage} {l l' : Lens} {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}

theorem isClosed_con (ha : ProperLine a.pos) (hC : ProperLine c.pos) : IsClosed (Con a c) := by
  have h1 : IsClosed (lineArc c.pos '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn (lineArc_continuousOn hC)).isClosed
  exact (lineArc_continuousOn ha).preimage_isClosed_of_isClosed isClosed_Icc h1

namespace Str

variable (H : Str a c)
include H

theorem cof (hl : l.incident a c) : ∃ s₀ s₁ t₀ t₁, Cof a c l s₀ s₁ t₀ t₁ := by
  obtain ⟨s₀, s₁, t₀, t₁, h, e1, e2, e3⟩ := N40_4Fin.cell_of_incident H.la H.lc H.h1 hl
  exact ⟨s₀, s₁, t₀, t₁, h, e1, e2, e3⟩

/-- The order of the contacts on the two lines. -/
theorem lt_iff {s s' t t' : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (ht' : t' ∈ Icc (0:ℝ) 1)
    (e : lineArc a.pos s = lineArc c.pos t) (e' : lineArc a.pos s' = lineArc c.pos t') : s < s' ↔ t < t' := by
  refine ⟨contact_lt H.la H.lc H.h1 hs ht hs' ht' e e', fun h => ?_⟩
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h1 | h1
  · rw [h1, e] at e'
    exact h.ne (lineArc_injOn H.lc ht ht' e')
  · exact absurd (contact_lt H.la H.lc H.h1 hs' ht' hs ht e' e h1) (not_lt.2 h.le)

/-- The arc of a cell on the second line has no contact. -/
theorem free_c (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) : ∀ t ∈ Ioo t₀ t₁, ∀ s ∈ Icc (0:ℝ) 1, lineArc a.pos s ≠ lineArc c.pos t := by
  intro t ht s hs e
  have htI : t ∈ Icc (0:ℝ) 1 := h.tIcc (Ioo_subset_Icc_self ht)
  exact h.free s ⟨(H.lt_iff h.s0I hs h.t0I htI h.opening e).2 ht.1, (H.lt_iff hs h.s1I htI h.t1I e h.closing).2 ht.2⟩ t htI e

/-- A cell around a point of the first line which is not a contact. -/
theorem cell_a {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hn : y ∉ Con a c) :
    ∃ s₀ s₁ t₀ t₁, Cell a.pos c.pos s₀ s₁ t₀ t₁ ∧ y ∈ Ioo s₀ s₁ := by
  have h0 : (0:ℝ) ∈ Con a c := ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [lineArc_zero, lineArc_zero]⟩
  have h1 : (1:ℝ) ∈ Con a c := ⟨⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [lineArc_one, lineArc_one]⟩
  have hc := isClosed_con H.la H.lc
  have k1 : IsCompact (Con a c ∩ Icc 0 y) := isCompact_Icc.inter_left hc
  have k2 : IsCompact (Con a c ∩ Icc y 1) := isCompact_Icc.inter_left hc
  obtain ⟨s₀, ⟨⟨a1, t₀, a2, a3⟩, a4⟩, a5⟩ := k1.exists_isGreatest ⟨0, h0, le_rfl, hy.1⟩
  obtain ⟨s₁, ⟨⟨b1, t₁, b2, b3⟩, b4⟩, b5⟩ := k2.exists_isLeast ⟨1, h1, hy.2, le_rfl⟩
  have c1 : s₀ < y := lt_of_le_of_ne a4.2 fun h => hn (h ▸ ⟨a1, t₀, a2, a3⟩)
  have c2 : y < s₁ := lt_of_le_of_ne b4.1 fun h => hn (h ▸ ⟨b1, t₁, b2, b3⟩)
  refine ⟨s₀, s₁, t₀, t₁, ⟨a1.1, c1.trans c2, b1.2, a2.1, (H.lt_iff a1 b1 a2 b2 a3.symm b3.symm).1 (c1.trans c2), b2.2, a3.symm, b3.symm, ?_⟩, c1, c2⟩
  intro s hs t ht e
  have hsc : s ∈ Con a c := ⟨⟨a1.1.trans hs.1.le, hs.2.le.trans b1.2⟩, t, ht, e.symm⟩
  rcases le_total s y with h | h
  · exact absurd (a5 ⟨hsc, hsc.1.1, h⟩) (not_le.2 hs.1)
  · exact absurd (b5 ⟨hsc, h, hsc.1.2⟩) (not_le.2 hs.2)

/-- A cell around a point of the second line which is not a contact. -/
theorem cell_c {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hn : y ∉ Con c a) :
    ∃ s₀ s₁ t₀ t₁, Cell a.pos c.pos s₀ s₁ t₀ t₁ ∧ y ∈ Ioo t₀ t₁ := by
  have h0 : (0:ℝ) ∈ Con c a := ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [lineArc_zero, lineArc_zero]⟩
  have h1 : (1:ℝ) ∈ Con c a := ⟨⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [lineArc_one, lineArc_one]⟩
  have hc := isClosed_con H.lc H.la
  have k1 : IsCompact (Con c a ∩ Icc 0 y) := isCompact_Icc.inter_left hc
  have k2 : IsCompact (Con c a ∩ Icc y 1) := isCompact_Icc.inter_left hc
  obtain ⟨s₀, ⟨⟨a1, t₀, a2, a3⟩, a4⟩, a5⟩ := k1.exists_isGreatest ⟨0, h0, le_rfl, hy.1⟩
  obtain ⟨s₁, ⟨⟨b1, t₁, b2, b3⟩, b4⟩, b5⟩ := k2.exists_isLeast ⟨1, h1, hy.2, le_rfl⟩
  have c1 : s₀ < y := lt_of_le_of_ne a4.2 fun h => hn (h ▸ ⟨a1, t₀, a2, a3⟩)
  have c2 : y < s₁ := lt_of_le_of_ne b4.1 fun h => hn (h ▸ ⟨b1, t₁, b2, b3⟩)
  refine ⟨t₀, t₁, s₀, s₁, ⟨a2.1, (H.lt_iff a2 b2 a1 b1 a3 b3).2 (c1.trans c2), b2.2, a1.1, c1.trans c2, b1.2, a3, b3, ?_⟩, c1, c2⟩
  intro t ht s hs e
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨a2.1.trans ht.1.le, ht.2.le.trans b2.2⟩
  have hsc : s ∈ Con c a := ⟨hs, t, htI, e⟩
  have d1 := (H.lt_iff a2 htI a1 hs a3 e).1 ht.1
  have d2 := (H.lt_iff htI b2 hs b1 e b3).1 ht.2
  rcases le_total s y with h | h
  · exact absurd (a5 ⟨hsc, hsc.1.1, h⟩) (not_le.2 d1)
  · exact absurd (b5 ⟨hsc, h, hsc.1.2⟩) (not_le.2 d2)

/-- Two cells with a common point of the first line are equal. -/
theorem same_a (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) (h' : Cell a.pos c.pos s₀' s₁' t₀' t₁') {y : ℝ} (hy : y ∈ Ioo s₀ s₁)
    (hy' : y ∈ Ioo s₀' s₁') : s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
  have e1 : s₀ = s₀' := by
    rcases lt_trichotomy s₀ s₀' with g | g | g
    · exact absurd h'.opening (h.free _ ⟨g, hy'.1.trans hy.2⟩ _ h'.t0I)
    · exact g
    · exact absurd h.opening (h'.free _ ⟨g, hy.1.trans hy'.2⟩ _ h.t0I)
  have e2 : s₁ = s₁' := by
    rcases lt_trichotomy s₁ s₁' with g | g | g
    · exact absurd h.closing (h'.free _ ⟨hy'.1.trans hy.2, g⟩ _ h.t1I)
    · exact g
    · exact absurd h'.closing (h.free _ ⟨hy.1.trans hy'.2, g⟩ _ h'.t1I)
  refine ⟨e1, e2, lineArc_injOn H.lc h.t0I h'.t0I ?_, lineArc_injOn H.lc h.t1I h'.t1I ?_⟩
  · rw [← h.opening, ← h'.opening, e1]
  · rw [← h.closing, ← h'.closing, e2]

/-- Two cells with a common point of the second line are equal. -/
theorem same_c (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) (h' : Cell a.pos c.pos s₀' s₁' t₀' t₁') {y : ℝ} (hy : y ∈ Ioo t₀ t₁)
    (hy' : y ∈ Ioo t₀' t₁') : s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
  have e1 : t₀ = t₀' := by
    rcases lt_trichotomy t₀ t₀' with g | g | g
    · exact absurd h'.opening (H.free_c h _ ⟨g, hy'.1.trans hy.2⟩ _ h'.s0I)
    · exact g
    · exact absurd h.opening (H.free_c h' _ ⟨g, hy.1.trans hy'.2⟩ _ h.s0I)
  have e2 : t₁ = t₁' := by
    rcases lt_trichotomy t₁ t₁' with g | g | g
    · exact absurd h.closing (H.free_c h' _ ⟨hy'.1.trans hy.2, g⟩ _ h.s1I)
    · exact g
    · exact absurd h'.closing (H.free_c h _ ⟨hy.1.trans hy'.2, g⟩ _ h'.s1I)
  refine ⟨lineArc_injOn H.la h.s0I h'.s0I ?_, lineArc_injOn H.la h.s1I h'.s1I ?_, e1, e2⟩
  · rw [h.opening, h'.opening, e1]
  · rw [h.closing, h'.closing, e2]

theorem jor (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) : LQGMetric.JordanMap.IsJordanCurve (loop a.pos c.pos s₀ s₁ t₀ t₁) := h.jordan H.la H.lc

/-- **Two closed cells have only contacts in common.** -/
theorem meet_cell (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) (h' : Cell a.pos c.pos s₀' s₁' t₀' t₁') {w : ℂ}
    (hw : w ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁))) (hw' : w ∈ closure (jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁')))
    (hn : ¬ (w ∈ lineArc a.pos '' Icc 0 1 ∧ w ∈ lineArc c.pos '' Icc 0 1)) : s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
  -- a common interior point
  have hin : ∀ {v : ℂ}, v ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) → v ∈ jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') →
      s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
    intro v hv hv'
    have hvD := h.inside_Diam hv
    obtain ⟨z, rfl⟩ : v ∈ range pk := range_pk ▸ hvD
    have e := (h.comp_eq H.la H.lc H.h1 hv).symm.trans (h'.comp_eq H.la H.lc H.h1 hv')
    have e' : jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) = jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') := by
      have hi : ∀ {J : Set ℂ}, J ⊆ Diam → pk '' (pk ⁻¹' J) = J := fun hJ => image_preimage_eq_of_subset (range_pk ▸ hJ)
      rw [← hi h.inside_Diam, ← hi h'.inside_Diam, e]
    have e'' := congrArg frontier e'
    rw [InteractingSLE.WangWu.frontier_jordanIn (H.jor h), InteractingSLE.WangWu.frontier_jordanIn (H.jor h')] at e''
    have hm : ∀ y ∈ Ioo s₀ s₁, y ∈ Icc s₀' s₁' := fun y hy => by
      have : lineArc a.pos y ∈ loop a.pos c.pos s₀' s₁' t₀' t₁' := e'' ▸ .inl ⟨y, Ioo_subset_Icc_self hy, rfl⟩
      rcases this with ⟨x, hx, ex⟩ | ⟨x, hx, ex⟩
      · rwa [← lineArc_injOn H.la (h'.sIcc hx) (h.sIcc (Ioo_subset_Icc_self hy)) ex]
      · exact absurd ex.symm (h.free y hy x (h'.tIcc hx))
    obtain ⟨y, hy⟩ := exists_between h.slt
    obtain ⟨y1, hy1⟩ := exists_between hy.1
    obtain ⟨y2, hy2⟩ := exists_between hy.2
    exact H.same_a h h' hy ⟨(hm y1 ⟨hy1.1, hy1.2.trans hy.2⟩).1.trans_lt hy1.2, hy2.1.trans_le (hm y2 ⟨hy.1.trans hy2.1, hy2.2⟩).2⟩
  have hcl : ∀ {s₀ s₁ t₀ t₁ : ℝ}, Cell a.pos c.pos s₀ s₁ t₀ t₁ → w ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) →
      w ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) ∨ (∃ y ∈ Ioo s₀ s₁, w = lineArc a.pos y) ∨ ∃ y ∈ Ioo t₀ t₁, w = lineArc c.pos y := by
    intro s₀ s₁ t₀ t₁ h hw
    rw [InteractingSLE.WangWu.closure_jordanIn (H.jor h)] at hw
    rcases hw with hw | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact .inl hw
    · refine .inr (.inl ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, rfl⟩)
      · rintro rfl; exact hn ⟨⟨_, h.s0I, rfl⟩, _, h.t0I, h.opening.symm⟩
      · rintro rfl; exact hn ⟨⟨_, h.s1I, rfl⟩, _, h.t1I, h.closing.symm⟩
    · refine .inr (.inr ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, rfl⟩)
      · rintro rfl; exact hn ⟨⟨_, h.s0I, h.opening⟩, _, h.t0I, rfl⟩
      · rintro rfl; exact hn ⟨⟨_, h.s1I, h.closing⟩, _, h.t1I, rfl⟩
  have hop : ∀ {J J' : Set ℂ}, IsOpen J → w ∈ J → w ∈ closure J' → ∃ v, v ∈ J ∧ v ∈ J' := fun ho h1 h2 =>
    (mem_closure_iff.1 h2 _ ho h1).imp fun v hv => ⟨hv.1, hv.2⟩
  rcases hcl h hw with g | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · obtain ⟨v, v1, v2⟩ := hop (InteractingSLE.WangWu.isOpen_jordanIn (H.jor h)) g hw'
    exact hin v1 v2
  · rcases hcl h' hw' with g | ⟨y', hy', e⟩ | ⟨y', hy', e⟩
    · obtain ⟨v, v1, v2⟩ := hop (InteractingSLE.WangWu.isOpen_jordanIn (H.jor h')) g hw
      exact hin v2 v1
    · rw [← lineArc_injOn H.la (h.sIcc (Ioo_subset_Icc_self hy)) (h'.sIcc (Ioo_subset_Icc_self hy')) e] at hy'
      exact H.same_a h h' hy hy'
    · exact absurd e (h.free y hy y' (h'.tIcc (Ioo_subset_Icc_self hy')))
  · rcases hcl h' hw' with g | ⟨y', hy', e⟩ | ⟨y', hy', e⟩
    · obtain ⟨v, v1, v2⟩ := hop (InteractingSLE.WangWu.isOpen_jordanIn (H.jor h')) g hw
      exact hin v2 v1
    · exact absurd e.symm (H.free_c h y hy y' (h'.sIcc (Ioo_subset_Icc_self hy')))
    · rw [← lineArc_injOn H.lc (h.tIcc (Ioo_subset_Icc_self hy)) (h'.tIcc (Ioo_subset_Icc_self hy')) e] at hy'
      exact H.same_c h h' hy hy'

end Str

end IGBlueprint.Lib.N48_4Fin
