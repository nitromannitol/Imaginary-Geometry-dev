import IGBlueprint.Seeds
import IGBlueprint.Lib.N29_7FinTail
import IGBlueprint.Lib.N29_1SideCross
import IGBlueprint.Lib.N52_1FinHei

/-!
# The sheets of two lines from the singularity are apart

Deterministic plane topology: if the sheet `0` of a second line lies in the partitioned gap between the sheets `0` and `1`
of a first line, and these two share no arc, then it crosses no sheet of the first line and the height gap at a contact is
the difference of the offsets.

Parts 1 and 2 prove the lemma for the types of the library, part 3 transfers it to the copies in the namespace
`SheetsLight`, which state it with the definitions that are needed and no others.
-/

set_option autoImplicit false
noncomputable section

/-! ## Part 1: the middle line stays between the two outer lines

Written for the types of the library. `a` is the first line, `c` its translate by one turn, `b` the middle line. -/

namespace IGBlueprint.Lib.N29_7Fin

open Set Filter Topology Metric Complex
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open InteractingSLE.WangWu (jordanIn)

section
variable {f g : ℝ → ℂ}

/-- The pairs of times at which two compactified lines meet. -/
def sheetsK (f g : ℝ → ℂ) : Set (ℝ × ℝ) :=
  {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ lineArc f p.1 = lineArc g p.2}

theorem sheetsK_compact (hf : ProperLine f) (hg : ProperLine g) : IsCompact (sheetsK f g) := by
  have hIc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hu2 : ContinuousOn (fun p : ℝ × ℝ => lineArc f p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (lineArc_continuousOn hf).comp continuous_fst.continuousOn fun p hp => hp.1
  have hv2 : ContinuousOn (fun p : ℝ × ℝ => lineArc g p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (lineArc_continuousOn hg).comp continuous_snd.continuousOn fun p hp => hp.2
  have h1 : IsClosed ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      (fun p : ℝ × ℝ => (lineArc f p.1, lineArc g p.2)) ⁻¹' {q : ℂ × ℂ | q.1 = q.2}) :=
    (hu2.prodMk hv2).preimage_isClosed_of_isClosed hIc.isClosed (isClosed_eq continuous_fst continuous_snd)
  have h2 : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      (fun p : ℝ × ℝ => (lineArc f p.1, lineArc g p.2)) ⁻¹' {q : ℂ × ℂ | q.1 = q.2}) :=
    hIc.of_isClosed_subset h1 inter_subset_left
  exact h2

theorem sheetsK_zero : ((0 : ℝ), (0 : ℝ)) ∈ sheetsK f g :=
  ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by
    show lineArc f 0 = lineArc g 0
    rw [lineArc_zero, lineArc_zero]⟩

theorem sheetsK_one : ((1 : ℝ), (1 : ℝ)) ∈ sheetsK f g :=
  ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩, by
    show lineArc f 1 = lineArc g 1
    rw [lineArc_one, lineArc_one]⟩

/-- A time of the lower line off the upper line lies in the open interval of a cell. -/
theorem sheets_cell_at (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hn : ∀ t ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g t) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ s ∈ Ioo s₀ s₁ := by
  have hK := sheetsK_compact hf hg
  have hc0 : IsClosed {p : ℝ × ℝ | p.1 ≤ s} := isClosed_le continuous_fst continuous_const
  have hc1 : IsClosed {p : ℝ × ℝ | s ≤ p.1} := isClosed_le continuous_const continuous_fst
  obtain ⟨⟨s₀, t₀⟩, hp₀, hmax⟩ := (hK.inter_right hc0).exists_isMaxOn
    ⟨((0 : ℝ), (0 : ℝ)), sheetsK_zero, hs.1⟩ continuous_fst.continuousOn
  obtain ⟨⟨s₁, t₁⟩, hp₁, hmin⟩ := (hK.inter_right hc1).exists_isMinOn
    ⟨((1 : ℝ), (1 : ℝ)), sheetsK_one, hs.2⟩ continuous_fst.continuousOn
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := hp₀.1.1.1
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := hp₀.1.1.2
  have e₀ : lineArc f s₀ = lineArc g t₀ := hp₀.1.2
  have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := hp₁.1.1.1
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := hp₁.1.1.2
  have e₁ : lineArc f s₁ = lineArc g t₁ := hp₁.1.2
  have l₀ : s₀ < s := lt_of_le_of_ne hp₀.2 fun h => hn t₀ ht₀ (by rw [← h]; exact e₀)
  have l₁ : s < s₁ := lt_of_le_of_ne hp₁.2 fun h => hn t₁ ht₁ (by rw [h]; exact e₁)
  refine ⟨s₀, s₁, t₀, t₁, ⟨hs₀.1, l₀.trans l₁, hs₁.2, ht₀.1,
    contact_lt hf hg hfg hs₀ ht₀ hs₁ ht₁ e₀ e₁ (l₀.trans l₁), ht₁.2, e₀, e₁, ?_⟩, l₀, l₁⟩
  intro x hx t ht he
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.trans hx.1.le, hx.2.le.trans hs₁.2⟩
  have hxK : ((x, t) : ℝ × ℝ) ∈ sheetsK f g := ⟨⟨hxI, ht⟩, he⟩
  rcases le_total x s with h | h
  · have h2 : ((x, t) : ℝ × ℝ) ∈ sheetsK f g ∩ {p : ℝ × ℝ | p.1 ≤ s} := ⟨hxK, h⟩
    have h3 : x ≤ s₀ := hmax h2
    exact absurd hx.1 (not_lt.2 h3)
  · have h2 : ((x, t) : ℝ × ℝ) ∈ sheetsK f g ∩ {p : ℝ × ℝ | s ≤ p.1} := ⟨hxK, h⟩
    have h3 : s₁ ≤ x := hmin h2
    exact absurd hx.2 (not_lt.2 h3)

/-- A time of the upper line off the lower line lies in the open interval of a cell. -/
theorem sheets_cell_at' (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hn : ∀ s ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g t) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ t ∈ Ioo t₀ t₁ := by
  have hK := sheetsK_compact hf hg
  have hc0 : IsClosed {p : ℝ × ℝ | p.2 ≤ t} := isClosed_le continuous_snd continuous_const
  have hc1 : IsClosed {p : ℝ × ℝ | t ≤ p.2} := isClosed_le continuous_const continuous_snd
  obtain ⟨⟨s₀, t₀⟩, hp₀, hmax⟩ := (hK.inter_right hc0).exists_isMaxOn
    ⟨((0 : ℝ), (0 : ℝ)), sheetsK_zero, ht.1⟩ continuous_snd.continuousOn
  obtain ⟨⟨s₁, t₁⟩, hp₁, hmin⟩ := (hK.inter_right hc1).exists_isMinOn
    ⟨((1 : ℝ), (1 : ℝ)), sheetsK_one, ht.2⟩ continuous_snd.continuousOn
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := hp₀.1.1.1
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := hp₀.1.1.2
  have e₀ : lineArc f s₀ = lineArc g t₀ := hp₀.1.2
  have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := hp₁.1.1.1
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := hp₁.1.1.2
  have e₁ : lineArc f s₁ = lineArc g t₁ := hp₁.1.2
  have l₀ : t₀ < t := lt_of_le_of_ne hp₀.2 fun h => hn s₀ hs₀ (by rw [← h]; exact e₀)
  have l₁ : t < t₁ := lt_of_le_of_ne hp₁.2 fun h => hn s₁ hs₁ (by rw [h]; exact e₁)
  have hss : s₀ < s₁ := (contact_lt_iff hf hg hfg hs₀ ht₀ hs₁ ht₁ e₀ e₁).2 (l₀.trans l₁)
  refine ⟨s₀, s₁, t₀, t₁, ⟨hs₀.1, hss, hs₁.2, ht₀.1, l₀.trans l₁, ht₁.2, e₀, e₁, ?_⟩, l₀, l₁⟩
  intro x hx r hr he
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.trans hx.1.le, hx.2.le.trans hs₁.2⟩
  have hxK : ((x, r) : ℝ × ℝ) ∈ sheetsK f g := ⟨⟨hxI, hr⟩, he⟩
  have r₀ : t₀ < r := contact_lt hf hg hfg hs₀ ht₀ hxI hr e₀ he hx.1
  have r₁ : r < t₁ := contact_lt hf hg hfg hxI hr hs₁ ht₁ he e₁ hx.2
  rcases le_total r t with h | h
  · have h2 : ((x, r) : ℝ × ℝ) ∈ sheetsK f g ∩ {p : ℝ × ℝ | p.2 ≤ t} := ⟨hxK, h⟩
    have h3 : r ≤ t₀ := hmax h2
    exact absurd r₀ (not_lt.2 h3)
  · have h2 : ((x, r) : ℝ × ℝ) ∈ sheetsK f g ∩ {p : ℝ × ℝ | t ≤ p.2} := ⟨hxK, h⟩
    have h3 : t₁ ≤ r := hmin h2
    exact absurd r₁ (not_lt.2 h3)

/-- Between two times there is a time off the second line, if no arc of the first line lies in the second. -/
theorem sheets_free (hg : ProperLine g) (hns : ∀ x y : ℝ, x < y → ¬ f '' Icc x y ⊆ range g) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ s ∈ Ioo x y, ∀ r ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g r := by
  obtain ⟨m₁, h1, h2⟩ := _root_.exists_between hxy
  obtain ⟨m₂, h3, h4⟩ := _root_.exists_between h2
  have hm₁ : m₁ ∈ Ioo (0 : ℝ) 1 := ⟨hx.trans_lt h1, h2.trans_le hy⟩
  have hm₂ : m₂ ∈ Ioo (0 : ℝ) 1 := ⟨hm₁.1.trans h3, h4.trans_le hy⟩
  obtain ⟨w, hw, hwc⟩ := not_subset.1 (hns _ _ (lt_strictMono hm₁ hm₂ h3))
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt z
  refine ⟨s, ⟨h1.trans_le ((lt_strictMono.le_iff_le hm₁ hs).1 hz.1),
    ((lt_strictMono.le_iff_le hs hm₂).1 hz.2).trans_lt h4⟩, fun r hr he => ?_⟩
  have hr' : r ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hr (by rw [← he]; exact lineArc_mem hs)
  rw [lineArc_mid hs, lineArc_mid hr'] at he
  exact hwc ⟨_, (pk_injective he).symm⟩

theorem sheets_pk_closure {O : Set ℂ} {z : ℂ} (hz : pk z ∈ closure (pk '' O)) : z ∈ closure O := by
  rw [_root_.mem_closure_iff]
  intro V hV hzV
  obtain ⟨x, hx1, hx2⟩ := _root_.mem_closure_iff.1 hz (pk '' V) (isOpenMap_pk _ hV) (mem_image_of_mem _ hzV)
  obtain ⟨v, hv, rfl⟩ := hx1
  obtain ⟨w, hw, he⟩ := hx2
  have : w = v := pk_injective he
  subst this
  exact ⟨w, hv, hw⟩

end

section
variable {a b c : Passage}

/-- Every cell is the room of an incident lens with the same two ends. -/
theorem sheets_lens (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos) (hac : Below a.pos c.pos)
    {s₀ s₁ t₀ t₁ : ℝ} (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) :
    ∃ l : Lens, l.incident a c ∧ l.entry = pt (lineArc a.pos s₀) ∧ l.exit = pt (lineArc a.pos s₁) ∧
      l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
  have hC : ProperLine c.pos := hc ▸ N29_2.properLine_deck ha 1
  have hJ := h.jordan ha hC
  obtain ⟨w, hw⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  obtain ⟨z, hz, rfl⟩ := h.inside_gap ha hC hac hw
  obtain ⟨l, hl, hld⟩ := exists_incident ha hc hac (show z ∈ a.gapRegion c from hz)
  obtain ⟨x₀, x₁, y₀, y₁, h', hen, hex, hroom⟩ := cell_of_incident ha hc hac hl
  have hU : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) :=
    hld.trans (h.comp_eq ha hC hac hw)
  have hr : l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
    show packed '' points l.dom = _
    have e : (packed : ℂ → Sph) = pt ∘ pk := rfl
    rw [e, image_comp, hU, image_preimage_eq_iff.2 (range_pk ▸ h.inside_Diam)]
  have hpt : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h
  have hJJ : jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) = jordanIn (loop a.pos c.pos x₀ x₁ y₀ y₁) :=
    image_injective.2 hpt (hr.symm.trans hroom)
  have k1 : ∀ s ∈ Icc s₀ s₁, s ∈ Icc x₀ x₁ := fun s hs => by
    have h1 := h.loop_closure ha hC (Or.inl ⟨s, hs, rfl⟩)
    rw [hJJ] at h1
    exact h'.mem_times ha ha hC (Below.refl _) hac h'.s0I h'.s1I h'.slt rfl rfl (h.sIcc hs) h1
  have k2 : ∀ s ∈ Icc x₀ x₁, s ∈ Icc s₀ s₁ := fun s hs => by
    have h1 := h'.loop_closure ha hC (Or.inl ⟨s, hs, rfl⟩)
    rw [← hJJ] at h1
    exact h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl (h'.sIcc hs) h1
  have e0 : x₀ = s₀ := le_antisymm (k1 s₀ ⟨le_rfl, h.slt.le⟩).1 (k2 x₀ ⟨le_rfl, h'.slt.le⟩).1
  have e1 : x₁ = s₁ := le_antisymm (k2 x₁ ⟨h'.slt.le, le_rfl⟩).2 (k1 s₁ ⟨h.slt.le, le_rfl⟩).2
  exact ⟨l, hl, by rw [hen, e0], by rw [hex, e1], hr⟩

/-- The passage of the middle line through a cell. -/
structure SheetsPass (a b c : Passage) (s₀ s₁ q₀ q₁ : ℝ) : Prop where
  cell : ∃ t₀ t₁, Cell a.pos c.pos s₀ s₁ t₀ t₁
  lens : ∃ l : Lens, l.incident a c ∧ l.exit = pt (lineArc a.pos s₁)
  m0 : q₀ ∈ Icc (0 : ℝ) 1
  m1 : q₁ ∈ Icc (0 : ℝ) 1
  hlt : q₀ < q₁
  e0 : lineArc b.pos q₀ = lineArc a.pos s₀
  e1 : lineArc b.pos q₁ = lineArc a.pos s₁
  adm : ∀ q ∈ Icc q₀ q₁, lineArc b.pos q ∈ N29_5Fin.Adm a.pos c.pos

theorem sheets_pass (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (hac : Below a.pos c.pos) (hP : logPartition a b c) {s₀ s₁ t₀ t₁ : ℝ}
    (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) :
    ∃ q₀ q₁, SheetsPass a b c s₀ s₁ q₀ q₁ ∧ ∀ q ∈ Icc (0 : ℝ) 1,
      lineArc b.pos q ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) → q ∈ Icc q₀ q₁ := by
  have hC : ProperLine c.pos := hc ▸ N29_2.properLine_deck ha 1
  obtain ⟨l, hl, hen, hex, hroom⟩ := sheets_lens ha hc hac h
  obtain ⟨q₀, hq₀, q₁, hq₁, hlt, e0, e1, e2, e3, htime⟩ := middle_times hb hP hl hen hex (entry_ne_exit hl.1)
  have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  have htr := (hP.2.2.2.2.2.1 l hl).2.1
  rw [e2, e3, (between_eq hb hq₀ hq₁ hlt).1] at htr
  refine ⟨q₀, q₁, ⟨⟨t₀, t₁, h⟩, ⟨l, hl, hex⟩, hq₀, hq₁, hlt, e0, e1, fun q hq => ?_⟩, fun q hq hqc => ?_⟩
  · have h1 : pt (lineArc b.pos q) ∈ b.packedLine.trace ∩ closure l.room := by
      rw [← htr]
      exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have h2 := h1.2
    rw [hcl] at h2
    obtain ⟨w, hw, he⟩ := h2
    have he' : w = lineArc b.pos q := OnePoint.coe_injective he
    rw [← he']
    exact h.closed_adm ha hC hac hw
  · refine htime q hq ?_
    rw [hcl]
    exact ⟨_, hqc, rfl⟩

/-- **The middle line does not visit an open side**, if it can enter it only at common points of the outer lines. -/
theorem sheets_avoid (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (hac : Below a.pos c.pos) (hP : logPartition a b c)
    (hns : ∀ x y : ℝ, x < y → ¬ a.pos '' Icc x y ⊆ range c.pos) {O : Set ℂ} (hO : IsOpen O)
    (hA : ∀ w ∈ N29_5Fin.Adm a.pos c.pos, w ∉ pk '' O)
    (hE : ∀ q ∈ Icc (0 : ℝ) 1, lineArc b.pos q ∈ closure (pk '' O) → lineArc b.pos q ∉ pk '' O →
      (∃ s ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, lineArc a.pos s = lineArc b.pos q ∧
        lineArc a.pos s = lineArc c.pos r) ∨
      ∃ s₀ s₁ q₀ q₁, SheetsPass a b c s₀ s₁ q₀ q₁ ∧ q ∈ Ioo q₀ q₁) (x : ℝ) : b.pos x ∉ O := by
  intro hx
  have hC : ProperLine c.pos := hc ▸ N29_2.properLine_deck ha 1
  obtain ⟨τ, hτ, rfl⟩ := N29_5Fin.exists_lt x
  have hτI := Ioo_subset_Icc_self hτ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hβ := lineArc_continuousOn hb
  have hβi := lineArc_injOn hb
  have hPo : IsOpen (pk '' O) := isOpenMap_pk _ hO
  have hτP : lineArc b.pos τ ∈ pk '' O := by
    rw [lineArc_mid hτ]
    exact mem_image_of_mem _ hx
  have h0P : lineArc b.pos 0 ∉ pk '' O := fun h => by
    rw [lineArc_zero] at h
    exact neg_one_notMem_Diam (image_subset_Diam _ h)
  have h1P : lineArc b.pos 1 ∉ pk '' O := fun h => by
    rw [lineArc_one] at h
    exact one_notMem_Diam (image_subset_Diam _ h)
  -- the interval of times around `τ` in the open side
  have hEc : IsCompact (Icc (0 : ℝ) 1 ∩ lineArc b.pos ⁻¹' (pk '' O)ᶜ) :=
    isCompact_Icc.of_isClosed_subset (hβ.preimage_isClosed_of_isClosed isClosed_Icc hPo.isClosed_compl)
      inter_subset_left
  obtain ⟨t₁, ht₁, hmax⟩ := (hEc.inter_right (isClosed_Iic (a := τ))).exists_isGreatest
    ⟨0, ⟨h01, h0P⟩, hτ.1.le⟩
  obtain ⟨t₂, ht₂, hmin⟩ := (hEc.inter_right (isClosed_Ici (a := τ))).exists_isLeast
    ⟨1, ⟨h11, h1P⟩, hτ.2.le⟩
  have t₁I : t₁ ∈ Icc (0 : ℝ) 1 := ht₁.1.1
  have t₂I : t₂ ∈ Icc (0 : ℝ) 1 := ht₂.1.1
  have n₁ : lineArc b.pos t₁ ∉ pk '' O := ht₁.1.2
  have n₂ : lineArc b.pos t₂ ∉ pk '' O := ht₂.1.2
  have l₁ : t₁ < τ := lt_of_le_of_ne ht₁.2 fun h => n₁ (by rw [h]; exact hτP)
  have l₂ : τ < t₂ := lt_of_le_of_ne ht₂.2 fun h => n₂ (by rw [← h]; exact hτP)
  have l₁₂ : t₁ < t₂ := l₁.trans l₂
  have hin : ∀ q ∈ Ioo t₁ t₂, lineArc b.pos q ∈ pk '' O := by
    intro q hq
    by_contra hn
    have hqI : q ∈ Icc (0 : ℝ) 1 := ⟨t₁I.1.trans hq.1.le, hq.2.le.trans t₂I.2⟩
    rcases le_total q τ with h | h
    · exact absurd hq.1 (not_lt.2 (hmax ⟨⟨hqI, hn⟩, h⟩))
    · exact absurd hq.2 (not_lt.2 (hmin ⟨⟨hqI, hn⟩, h⟩))
  have hcl : ∀ q ∈ Icc t₁ t₂, lineArc b.pos q ∈ closure (pk '' O) := by
    intro q hq
    have h1 : ContinuousOn (lineArc b.pos) (closure (Ioo t₁ t₂)) := by
      rw [closure_Ioo l₁₂.ne]
      exact hβ.mono (Icc_subset_Icc t₁I.1 t₂I.2)
    have h2 : lineArc b.pos q ∈ closure (lineArc b.pos '' Ioo t₁ t₂) :=
      h1.image_closure ⟨q, by rw [closure_Ioo l₁₂.ne]; exact hq, rfl⟩
    have h3 : lineArc b.pos '' Ioo t₁ t₂ ⊆ pk '' O := by
      rintro _ ⟨y, hy, rfl⟩
      exact hin y hy
    exact closure_mono h3 h2
  -- a passage through a cell and the interval have no common times
  have hdis : ∀ {s₀ s₁ q₀ q₁ : ℝ}, SheetsPass a b c s₀ s₁ q₀ q₁ → q₀ < t₂ → q₁ ≤ t₁ := by
    intro s₀ s₁ q₀ q₁ h hq
    by_contra hn
    have hn' : t₁ < q₁ := not_le.1 hn
    obtain ⟨q, hq1, hq2⟩ := _root_.exists_between (max_lt (lt_min hq h.hlt) (lt_min l₁₂ hn'))
    have a1 : q₀ < q := (le_max_left _ _).trans_lt hq1
    have a2 : t₁ < q := (le_max_right _ _).trans_lt hq1
    have a3 : q < t₂ := hq2.trans_le (min_le_left _ _)
    have a4 : q < q₁ := hq2.trans_le (min_le_right _ _)
    exact hA _ (h.adm q ⟨a1.le, a4.le⟩) (hin q ⟨a2, a3⟩)
  -- the two ends of the interval are common points of the outer lines
  obtain ⟨s₁, hs₁, r₁, hr₁, e₁, f₁⟩ := (hE t₁ t₁I (hcl t₁ ⟨le_rfl, l₁₂.le⟩) n₁).resolve_right (by
    rintro ⟨x₀, x₁, q₀, q₁, h, hq⟩
    exact absurd hq.2 (not_lt.2 (hdis h (hq.1.trans l₁₂))))
  obtain ⟨s₂, hs₂, r₂, hr₂, e₂, f₂⟩ := (hE t₂ t₂I (hcl t₂ ⟨l₁₂.le, le_rfl⟩) n₂).resolve_right (by
    rintro ⟨x₀, x₁, q₀, q₁, h, hq⟩
    exact absurd (l₁₂.trans hq.2) (not_lt.2 (hdis h hq.1)))
  -- every cell before a contact with time at most `t₂` is passed before `t₁`
  have hbefore : ∀ {x₀ x₁ q₀ q₁ M m : ℝ}, SheetsPass a b c x₀ x₁ q₀ q₁ → M ∈ Icc (0 : ℝ) 1 →
      m ∈ Icc (0 : ℝ) 1 → m ≤ t₂ → lineArc a.pos M = lineArc b.pos m → x₁ ≤ M → q₁ ≤ t₁ := by
    intro x₀ x₁ q₀ q₁ M m h hM hm hmt he hx
    obtain ⟨l, hl, hex⟩ := h.lens
    refine hdis h (lt_of_lt_of_le (not_le.1 fun hle => ?_) hmt)
    exact no_return ha hc hac hb hP hns hl h.cell hex h.m0 h.m1 h.hlt h.e1 ⟨hx, hM.2⟩ ⟨hm.1, hle⟩ he
  have hfin : ∀ ε > 0, ∃ q ∈ Icc (0 : ℝ) t₁, dist (lineArc b.pos t₂) (lineArc b.pos q) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (lineArc_continuousOn ha s₂ hs₂) ε hε
    rcases lt_trichotomy s₁ s₂ with hs | hs | hs
    · have hxs : max s₁ (s₂ - δ) < s₂ := max_lt hs (by linarith)
      obtain ⟨y, hy, hyc⟩ := sheets_free hC hns (hs₁.1.trans (le_max_left _ _)) hxs hs₂.2
      have y1 : s₁ < y := (le_max_left _ _).trans_lt hy.1
      have y2 : s₂ - δ < y := (le_max_right _ _).trans_lt hy.1
      obtain ⟨x₀, x₁, u₀, u₁, hcell, hyx⟩ := sheets_cell_at ha hC hac ⟨hs₁.1.trans y1.le, hy.2.le.trans hs₂.2⟩ hyc
      obtain ⟨q₀, q₁, h, -⟩ := sheets_pass ha hb hc hac hP hcell
      have hx1 : x₁ ≤ s₂ := by
        by_contra hn
        exact hcell.free s₂ ⟨hyx.1.trans hy.2, not_le.1 hn⟩ r₂ hr₂ f₂
      refine ⟨q₁, ⟨h.m1.1, hbefore h hs₂ t₂I le_rfl e₂ hx1⟩, ?_⟩
      rw [← e₂, h.e1, dist_comm]
      refine hd hcell.s1I ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [hyx.2]
    · exact absurd (hβi t₁I t₂I (by rw [← e₁, ← e₂, hs])) l₁₂.ne
    · have hxs : s₂ < min s₁ (s₂ + δ) := lt_min hs (by linarith)
      obtain ⟨y, hy, hyc⟩ := sheets_free hC hns hs₂.1 hxs ((min_le_left _ _).trans hs₁.2)
      have y1 : y < s₁ := hy.2.trans_le (min_le_left _ _)
      have y2 : y < s₂ + δ := hy.2.trans_le (min_le_right _ _)
      obtain ⟨x₀, x₁, u₀, u₁, hcell, hyx⟩ := sheets_cell_at ha hC hac ⟨hs₂.1.trans hy.1.le, y1.le.trans hs₁.2⟩ hyc
      obtain ⟨q₀, q₁, h, -⟩ := sheets_pass ha hb hc hac hP hcell
      have hx0 : s₂ ≤ x₀ := by
        by_contra hn
        exact hcell.free s₂ ⟨not_le.1 hn, hy.1.trans hyx.2⟩ r₂ hr₂ f₂
      have hx1 : x₁ ≤ s₁ := by
        by_contra hn
        exact hcell.free s₁ ⟨hyx.1.trans y1, not_le.1 hn⟩ r₁ hr₁ f₁
      refine ⟨q₀, ⟨h.m0.1, h.hlt.le.trans (hbefore h hs₁ t₁I l₁₂.le e₁ hx1)⟩, ?_⟩
      rw [← e₂, h.e0, dist_comm]
      refine hd hcell.s0I ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hyx.1]
  have hK : IsClosed (lineArc b.pos '' Icc 0 t₁) :=
    (isCompact_Icc.image_of_continuousOn (hβ.mono (Icc_subset_Icc le_rfl t₁I.2))).isClosed
  have hlast : lineArc b.pos t₂ ∈ lineArc b.pos '' Icc 0 t₁ := by
    rw [← hK.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq, hdq⟩ := hfin ε hε
    exact ⟨_, ⟨q, hq, rfl⟩, hdq⟩
  obtain ⟨q, hq, he⟩ := hlast
  have hqt := hβi ⟨hq.1, hq.2.trans t₁I.2⟩ t₂I he
  linarith [hq.2]

/-- **The middle line lies between the outer lines.** -/
theorem sheets_strip (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (hP : logPartition a b c) (hns : ∀ x y : ℝ, x < y → ¬ a.pos '' Icc x y ⊆ range c.pos) :
    Below a.pos b.pos ∧ Below b.pos c.pos := by
  have hC : ProperLine c.pos := hc ▸ N29_2.properLine_deck ha 1
  have hac : Below a.pos c.pos := by
    have e : a.gapRegion c = Gap a.pos (deck 1 ∘ a.pos) := by rw [← hc]; rfl
    have h := hP.2.2.2.1.injOn
    rw [e] at h
    rw [hc]
    exact below_of_inj ha h
  have hdown : ∀ x, b.pos x ∉ downSet a.pos := by
    refine sheets_avoid ha hb hc hac hP hns ha.sides'.2.1 (fun w hw => hw.2.2) fun q hq h1 h2 => ?_
    rcases Icc_cases hq with rfl | rfl | hq'
    · exact Or.inl ⟨0, hq, 0, hq, by rw [lineArc_zero, lineArc_zero], by rw [lineArc_zero, lineArc_zero]⟩
    · exact Or.inl ⟨1, hq, 1, hq, by rw [lineArc_one, lineArc_one], by rw [lineArc_one, lineArc_one]⟩
    have e : lineArc b.pos q = pk (b.pos (lt q)) := lineArc_mid hq'
    rw [e] at h1 h2
    obtain ⟨x, hx⟩ := mem_range_of_notMem ha ((mem_closure_downSet ha).1 (sheets_pk_closure h1))
      fun h => h2 (mem_image_of_mem _ h)
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
    have hsq : lineArc a.pos s = lineArc b.pos q := by rw [e, lineArc_mid hs, hx]
    have hsI := Ioo_subset_Icc_self hs
    by_cases hn : ∃ r ∈ Icc (0 : ℝ) 1, lineArc a.pos s = lineArc c.pos r
    · obtain ⟨r, hr, h⟩ := hn
      exact Or.inl ⟨s, hsI, r, hr, hsq, h⟩
    · obtain ⟨s₀, s₁, t₀, t₁, h, hsm⟩ := sheets_cell_at ha hC hac hsI fun r hr h => hn ⟨r, hr, h⟩
      obtain ⟨q₀, q₁, hp, ht⟩ := sheets_pass ha hb hc hac hP h
      have hqm := ht q hq (by
        rw [← hsq]
        exact h.loop_closure ha hC (Or.inl ⟨s, Ioo_subset_Icc_self hsm, rfl⟩))
      refine Or.inr ⟨s₀, s₁, q₀, q₁, hp, lt_of_le_of_ne hqm.1 fun h' => ?_, lt_of_le_of_ne hqm.2 fun h' => ?_⟩
      · have h3 : lineArc a.pos s = lineArc a.pos s₀ := by rw [hsq, ← h', hp.e0]
        exact hsm.1.ne' (lineArc_injOn ha hsI h.s0I h3)
      · have h3 : lineArc a.pos s = lineArc a.pos s₁ := by rw [hsq, h', hp.e1]
        exact hsm.2.ne (lineArc_injOn ha hsI h.s1I h3)
  have hup : ∀ x, b.pos x ∉ upSet c.pos := by
    refine sheets_avoid ha hb hc hac hP hns hC.sides'.1 (fun w hw => hw.2.1) fun q hq h1 h2 => ?_
    rcases Icc_cases hq with rfl | rfl | hq'
    · exact Or.inl ⟨0, hq, 0, hq, by rw [lineArc_zero, lineArc_zero], by rw [lineArc_zero, lineArc_zero]⟩
    · exact Or.inl ⟨1, hq, 1, hq, by rw [lineArc_one, lineArc_one], by rw [lineArc_one, lineArc_one]⟩
    have e : lineArc b.pos q = pk (b.pos (lt q)) := lineArc_mid hq'
    rw [e] at h1 h2
    obtain ⟨x, hx⟩ := mem_range_of_notMem hC (fun h => h2 (mem_image_of_mem _ h))
      ((mem_closure_upSet hC).1 (sheets_pk_closure h1))
    obtain ⟨r, hr, rfl⟩ := N29_5Fin.exists_lt x
    have hrq : lineArc c.pos r = lineArc b.pos q := by rw [e, lineArc_mid hr, hx]
    have hrI := Ioo_subset_Icc_self hr
    by_cases hn : ∃ s ∈ Icc (0 : ℝ) 1, lineArc a.pos s = lineArc c.pos r
    · obtain ⟨s, hs, h⟩ := hn
      exact Or.inl ⟨s, hs, r, hrI, h.trans hrq, h⟩
    · obtain ⟨s₀, s₁, t₀, t₁, h, hrm⟩ := sheets_cell_at' ha hC hac hrI fun s hs h => hn ⟨s, hs, h⟩
      obtain ⟨q₀, q₁, hp, ht⟩ := sheets_pass ha hb hc hac hP h
      have hqm := ht q hq (by
        rw [← hrq]
        exact h.loop_closure ha hC (Or.inr ⟨r, Ioo_subset_Icc_self hrm, rfl⟩))
      refine Or.inr ⟨s₀, s₁, q₀, q₁, hp, lt_of_le_of_ne hqm.1 fun h' => ?_, lt_of_le_of_ne hqm.2 fun h' => ?_⟩
      · have h3 : lineArc c.pos r = lineArc c.pos t₀ := by rw [hrq, ← h', hp.e0, h.opening]
        exact hrm.1.ne' (lineArc_injOn hC hrI h.t0I h3)
      · have h3 : lineArc c.pos r = lineArc c.pos t₁ := by rw [hrq, h', hp.e1, h.closing]
        exact hrm.2.ne (lineArc_injOn hC hrI h.t1I h3)
  refine ⟨below_of_up ha hb ?_, below_of_down hb hC ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (mem_closure_upSet ha).2 (hdown x)
  · rintro _ ⟨x, rfl⟩
    exact (mem_closure_downSet hC).2 (hup x)

end

end IGBlueprint.Lib.N29_7Fin

/-! ## Part 2: the height gap at a contact of two ordered lines -/

namespace IGBlueprint.Lib.N52_1Fin

open Set Filter Topology Metric Bornology
open scoped Real
open IGBlueprint IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet logSecants_spec)

section
variable {f g : ℝ → ℂ}

attribute [local irreducible] pkArg N29_5Fin.turn

/-- `args_along` of `N52_1FinHeiA` with the two lines in either order. The proof is the one given there. -/
theorem sheets_args_along (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g ∨ Below g f) {s t x u : ℝ} (hst : f s = g t) (hx : x < s)
    (hu : u < t) {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Icc 0 1)) (h0 : σ 0 = f x) (h1 : σ 1 = g u)
    (hav : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y, s ≤ y → σ r ≠ f y) {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 1))
    (hDa : ∀ r ∈ Icc (0 : ℝ) 1, ArgOf (D r) (f s - σ r)) :
    logSecants univ g u t - logSecants univ f x s = D 1 - D 0 := by
  obtain ⟨x', hx', rfl⟩ := N29_5Fin.exists_lt x
  obtain ⟨s', hs', rfl⟩ := N29_5Fin.exists_lt s
  obtain ⟨u', hu', rfl⟩ := N29_5Fin.exists_lt u
  obtain ⟨t', ht', rfl⟩ := N29_5Fin.exists_lt t
  have hxs : x' < s' := (lt_strictMono.lt_iff_lt hx' hs').1 hx
  have hut : u' < t' := (lt_strictMono.lt_iff_lt hu' ht').1 hu
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ef := secant_turn hf hx' hs' hxs
  have eg := secant_turn hg hu' ht' hut
  have hw : lineArc f s' = lineArc g t' := by rw [lineArc_mid hs', lineArc_mid ht', hst]
  set w := lineArc f s' with hwd
  have hwm : w = pk (f (lt s')) := lineArc_mid hs'
  rw [← hw] at eg
  have fc := lineArc_continuousOn hf
  have gc := lineArc_continuousOn hg
  have fi := lineArc_injOn hf
  -- the two paths one after the other
  set v : ℝ → ℂ := fun r => if r ≤ x' then lineArc f r else pk (σ (r - x')) with hv
  have v1 : EqOn v (lineArc f) (Icc 0 x') := fun r hr => ite_eq_left hr.2
  have v2 : EqOn v (fun r => pk (σ (r - x'))) (Icc x' (x' + 1)) := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]
      show (if x' ≤ x' then lineArc f x' else _) = pk (σ (x' - x'))
      rw [ite_eq_left le_rfl, sub_self, h0, lineArc_mid hx']
    · exact ite_eq_right (not_le.2 h)
  have hsh : MapsTo (fun r : ℝ => r - x') (Icc x' (x' + 1)) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have c2 : ContinuousOn (fun r => pk (σ (r - x'))) (Icc x' (x' + 1)) :=
    continuous_pk.comp_continuousOn (hσ.comp (by fun_prop) hsh)
  have hv1 : ContinuousOn v (Icc 0 x') := (fc.mono (Icc_subset_Icc le_rfl hx'.2.le)).congr v1
  have hv2 : ContinuousOn v (Icc x' (x' + 1)) := c2.congr v2
  have hvc : ContinuousOn v (Icc 0 (x' + 1)) := by
    rw [← Icc_union_Icc_eq_Icc hx'.1.le (by linarith : x' ≤ x' + 1)]
    exact hv1.union_of_isClosed hv2 isClosed_Icc isClosed_Icc
  -- the connected set which sees both paths
  set S : Set ℂ := lineArc f '' Icc s' 1 ∪ (fun y : ℝ => (y : ℂ)) '' Ici 1 with hS
  have hSc : IsPreconnected S := by
    refine (isPreconnected_Icc.image _ (fc.mono (Icc_subset_Icc hs'.1.le le_rfl))).union 1 ⟨1, ⟨hs'.2.le, le_rfl⟩, lineArc_one⟩
      ⟨1, mem_Ici.2 le_rfl, by simp⟩ (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn)
  have hwS : w ∈ S := Or.inl ⟨s', ⟨le_rfl, hs'.2.le⟩, rfl⟩
  have m1 : (-1 : ℂ) ∉ (fun y : ℝ => (y : ℂ)) '' Ici 1 := by
    rintro ⟨y, hy, he⟩
    have h2 := congrArg Complex.re he
    have h3 : (1 : ℝ) ≤ y := hy
    simp at h2; linarith
  have offf : ∀ r ∈ Icc 0 x', lineArc f r ∉ S := by
    rintro r hr (⟨y, hy, he⟩ | h)
    · have := fi ⟨hs'.1.le.trans hy.1, hy.2⟩ ⟨hr.1, hr.2.trans hx'.2.le⟩ he
      linarith [hy.1, hr.2]
    · rcases hr.1.eq_or_lt with h3 | h3
      · rw [← h3, lineArc_zero] at h; exact m1 h
      · exact Diam_notMem_ray (lineArc_mem ⟨h3, hr.2.trans_lt hx'.2⟩) h
  have offg : ∀ r ∈ Icc 0 u', lineArc g r ∉ S := by
    rintro r hr (⟨y, hy, he⟩ | h)
    · have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.le.trans hy.1, hy.2⟩
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hu'.2.le⟩
      have hs'' : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.le, hs'.2.le⟩
      have ht'' : t' ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2.le⟩
      have h3 : t' ≤ r := by
        rcases hfg with h4 | h4
        · exact (contact_le_iff hf hg h4 hs'' ht'' hy' hr' hw he).1 hy.1
        · exact (contact_le_iff hg hf h4 ht'' hs'' hr' hy' hw.symm he.symm).2 hy.1
      linarith [hr.2]
    · rcases hr.1.eq_or_lt with h3 | h3
      · rw [← h3, lineArc_zero] at h; exact m1 h
      · exact Diam_notMem_ray (lineArc_mem ⟨h3, hr.2.trans_lt hu'.2⟩) h
  have offσ : ∀ r ∈ Icc (0 : ℝ) 1, pk (σ r) ∉ S := by
    rintro r hr (⟨y, hy, he⟩ | h)
    · have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.le.trans hy.1, hy.2⟩
      have hyo : y ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam hy' (he ▸ pk_mem _)
      rw [lineArc_mid hyo] at he
      exact hav r hr (lt y) (lt_strictMono.monotoneOn hs' hyo hy.1) (pk_injective he).symm
    · exact Diam_notMem_ray (pk_mem _) h
  have offv : ∀ r ∈ Icc 0 (x' + 1), v r ∉ S := fun r hr => by
    rcases le_total r x' with h | h
    · rw [v1 ⟨hr.1, h⟩]; exact offf r ⟨hr.1, h⟩
    · rw [v2 ⟨h, hr.2⟩]; exact offσ _ (hsh ⟨h, hr.2⟩)
  have key : turn v 0 (x' + 1) w = turn (lineArc g) 0 u' w := by
    refine turn_eq_of_unbounded (by linarith [hx'.1]) hu'.1.le hvc (gc.mono (Icc_subset_Icc le_rfl hu'.2.le)) ?_ ?_ hSc offv
      offg (tail_unbounded _) hwS
    · rw [v1 ⟨le_rfl, hx'.1.le⟩, lineArc_zero, lineArc_zero]
    · rw [v2 ⟨by linarith, le_rfl⟩]
      show pk (σ (x' + 1 - x')) = _
      rw [add_sub_cancel_left, h1, lineArc_mid hu']
  have hzv : ∀ r ∈ Icc 0 (x' + 1), v r ≠ w := fun r hr h => offv r hr (h ▸ hwS)
  rw [turn_two hx'.1.le (by linarith : x' ≤ x' + 1) hvc hzv, turn_congr hx'.1.le v1] at key
  -- the turn along the second path
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, σ r ≠ f (lt s') := fun r hr => hav r hr _ le_rfl
  have hE : (turn v x' (x' + 1) w).im = (D 1 + pkArg (σ 1) (f (lt s'))) - (D 0 + pkArg (σ 0) (f (lt s'))) := by
    rw [turn_congr (by linarith : x' ≤ x' + 1) v2, hwm]
    exact turn_pk hσ hne hD hDa x'
  have key' := congrArg Complex.im key
  rw [Complex.add_im, hE, h0, h1] at key'
  rw [← hst] at eg
  linarith

end

/-- An argument of a secant from an argument in the straightening chart. -/
theorem sheets_argOf {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hL : PairLift univ F L) {z w : ℂ} (hz : F z = 0) (hne : w ≠ z)
    {x : ℝ} (hx : ArgOf x (-F w)) : ArgOf (x - L w z) (z - w) := by
  have h4 := N29_7Fin.argOf_div hx (hL.2 w (mem_univ _) z (mem_univ _) hne).1
  have e1 : z - w ≠ 0 := sub_ne_zero.2 hne.symm
  have e2 : -F w ≠ 0 := hx.1
  have e3 : -F w / ((F z - F w) / (z - w)) = z - w := by
    rw [hz, zero_sub, div_div_eq_mul_div]
    exact mul_div_cancel_left₀ _ e2
  rwa [e3] at h4

/-- **The height gap at a contact of two ordered lines is the difference of the offsets.** -/
theorem sheets_gap {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (hord : Below a.pos b.pos ∨ Below b.pos a.pos) (ea : a.arg = logSecants univ a.pos)
    (eb : b.arg = logSecants univ b.pos) {k s t d : ℝ} {e : Side} (h : a.signed b k s t e d) :
    d = b.offset - a.offset := by
  obtain ⟨⟨lA, -, hst⟩, F, hF, hfrom, m, n, ⟨hm, hn⟩, hd⟩ := h
  have hback := straight_angle hF lA hm
  obtain ⟨hL, hF0, N, hN, hmono, hreal⟩ := hF
  have hsN : s ∈ N := mem_of_mem_nhds hN
  -- a ball of the chart in which the first line is only seen near the contact
  obtain ⟨O₁, hO₁, hO₁N⟩ : ∃ O ∈ 𝓝 (a.pos s), ∀ y, a.pos y ∈ O → y ∈ N := by
    rw [(N29_9Fin.line_embedding ha).isInducing.nhds_eq_comap s] at hN
    obtain ⟨O, hO, h⟩ := hN
    exact ⟨O, hO, fun y hy => h hy⟩
  have hs0 : F.F.symm 0 = a.pos s := by rw [← hF0, F.F.symm_apply_apply]
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ ζ ∈ ball (0 : ℂ) ρ, F.F.symm ζ ∈ O₁ := by
    have h1 : ContinuousAt (fun ζ => F.F.symm ζ) 0 := F.F.symm.continuous.continuousAt
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), F.F.symm ζ ∈ O₁ := h1.eventually_mem (by
      show O₁ ∈ 𝓝 (F.F.symm 0)
      rw [hs0]; exact hO₁)
    exact Metric.eventually_nhds_iff_ball.1 h2
  have hFa : ∀ᶠ r in 𝓝[<] s, F.F (a.pos r) ∈ ball (0 : ℂ) ρ := by
    have h1 : ContinuousAt (fun r => F.F (a.pos r)) s := (F.F.continuous.comp ha.cont).continuousAt
    exact (h1.eventually_mem (by
      show ball (0 : ℂ) ρ ∈ 𝓝 (F.F (a.pos s))
      rw [hF0]; exact ball_mem_nhds _ hρ)).filter_mono nhdsWithin_le_nhds
  have hFb : ∀ᶠ u in 𝓝[<] t, F.F (b.pos u) ∈ ball (0 : ℂ) ρ := by
    have h1 : ContinuousAt (fun r => F.F (b.pos r)) t := (F.F.continuous.comp hb.cont).continuousAt
    exact (h1.eventually_mem (by
      show ball (0 : ℂ) ρ ∈ 𝓝 (F.F (b.pos t))
      rw [← hst, hF0]; exact ball_mem_nhds _ hρ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr1, hr2⟩, hrs⟩ := ((hback.and hFa).and eventually_mem_nhdsWithin).exists
  obtain ⟨u, hu0, ⟨hu1, hu2⟩, hut⟩ := (hfrom.2.and_eventually ((hn.and hFb).and eventually_mem_nhdsWithin)).exists
  have hrs' : r < s := hrs
  have hut' : u < t := hut
  have hrN : r ∈ N := hO₁N r (by
    have h1 := hball _ hr2
    rwa [F.F.symm_apply_apply] at h1)
  -- the two ends of the segment in the chart
  obtain ⟨ζ₀, hζ₀⟩ : ∃ w, w = F.F (a.pos r) := ⟨_, rfl⟩
  obtain ⟨ζ₁, hζ₁⟩ : ∃ w, w = F.F (b.pos u) := ⟨_, rfl⟩
  have i0 : ζ₀.im = 0 := by rw [hζ₀]; exact hreal r hrN
  have r0 : ζ₀.re < 0 := by
    have h1 : (F.F (a.pos r)).re < (F.F (a.pos s)).re := hmono hrN hsN hrs'
    rw [hF0, Complex.zero_re] at h1
    rw [hζ₀]; exact h1
  have i1 : 0 < -e.sign * ζ₁.im := by rw [hζ₁]; exact hu0
  have i1' : ζ₁.im ≠ 0 := fun h => by rw [h, mul_zero] at i1; exact lt_irrefl _ i1
  rw [← hζ₀] at hr2
  rw [← hζ₁] at hu2
  have h00 : Flattening.halfArg e (-ζ₀) = 0 :=
    N27_4Fin.halfArg_pos e (by rw [Complex.neg_im, i0, neg_zero]) (by rw [Complex.neg_re]; linarith)
  -- the segment
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℝ → ℂ, ζ = fun l => ((1 - l : ℝ) : ℂ) * ζ₀ + (l : ℂ) * ζ₁ := ⟨_, rfl⟩
  have hζc : Continuous ζ := by rw [hζd]; fun_prop
  have him : ∀ l, (ζ l).im = l * ζ₁.im := fun l => by
    simp only [hζd]; rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, i0]; ring
  have e0 : ζ 0 = ζ₀ := by simp [hζd]
  have e1 : ζ 1 = ζ₁ := by simp [hζd]
  have hζb : ∀ l ∈ Icc (0 : ℝ) 1, ζ l ∈ ball (0 : ℂ) ρ := fun l hl => by
    have h1 := (convex_ball (0 : ℂ) ρ) hr2 hu2 (sub_nonneg.2 hl.2) hl.1 (by ring)
    simp only [hζd]
    simpa only [Complex.real_smul] using h1
  have hζ0 : ∀ l, ζ l ≠ 0 := fun l h => by
    have h1 := him l
    rw [h, Complex.zero_im] at h1
    have h2 : l = 0 := (mul_eq_zero.1 h1.symm).resolve_right i1'
    rw [h2, e0] at h
    rw [h, Complex.zero_re] at r0
    exact lt_irrefl _ r0
  -- its preimage
  obtain ⟨σ, hσd⟩ : ∃ σ : ℝ → ℂ, σ = fun l => F.F.symm (ζ l) := ⟨_, rfl⟩
  have hσc : ContinuousOn σ (Icc 0 1) := by
    rw [hσd]; exact (F.F.symm.continuous.comp hζc).continuousOn
  have hσe : ∀ l, F.F (σ l) = ζ l := fun l => by
    simp only [hσd]; exact F.F.apply_symm_apply _
  have s0 : σ 0 = a.pos r := by
    simp only [hσd]; rw [e0, hζ₀, F.F.symm_apply_apply]
  have s1 : σ 1 = b.pos u := by
    simp only [hσd]; rw [e1, hζ₁, F.F.symm_apply_apply]
  have hav : ∀ l ∈ Icc (0 : ℝ) 1, ∀ y, s ≤ y → σ l ≠ a.pos y := fun l hl y hy h => by
    have hyN : y ∈ N := hO₁N y (by rw [← h]; simp only [hσd]; exact hball _ (hζb l hl))
    have h1 := hσe l
    rw [h] at h1
    have h2 := him l
    rw [← h1, hreal y hyN] at h2
    have h3 : l = 0 := (mul_eq_zero.1 h2.symm).resolve_right i1'
    rw [h3, s0] at h
    have h5 := ha.inj h
    linarith
  have hne : ∀ l ∈ Icc (0 : ℝ) 1, σ l ≠ a.pos s := fun l hl => hav l hl s le_rfl
  have key := sheets_args_along ha hb hord hst hrs' hut' hσc s0 s1 hav
    (D := fun l => Flattening.halfArg e (-ζ l) - F.L (σ l) (a.pos s)) ?_ ?_
  · simp only [e0, e1, s0, s1, h00] at key
    have h2 : a.arg r s + F.L (a.pos r) (a.pos s) = fullTurn * m := hr1
    have h4 : b.arg u t + F.L (b.pos u) (b.pos t) = Flattening.halfArg e (-F.F (b.pos u)) + fullTurn * n := hu1
    rw [ea] at h2
    rw [eb, ← hst, ← hζ₁] at h4
    have h5 : fullTurn * (n : ℝ) = fullTurn * m := by linarith
    have h6 : (n : ℝ) = m := mul_left_cancel₀ N27_3Fin.ft_pos.ne' h5
    have h7 : n = m := by exact_mod_cast h6
    rw [hd, h7, sub_self, Int.cast_zero, zero_mul, add_zero]
  · refine ContinuousOn.sub ?_ ?_
    · refine (N27_5Fin.halfArg_contOn e).comp hζc.neg.continuousOn fun l hl => ⟨?_, neg_ne_zero.2 (hζ0 l)⟩
      rw [Complex.neg_im, him]
      have h1 := mul_nonneg hl.1 i1.le
      linarith
    · have h1 : ContinuousOn (fun l => (σ l, a.pos s)) (Icc 0 1) := hσc.prodMk continuousOn_const
      exact hL.1.comp h1 fun l hl => ⟨mem_univ _, mem_univ _, hne l hl⟩
  · intro l hl
    refine sheets_argOf hL hF0 (hne l hl) ?_
    rw [hσe l]
    exact N27_5Fin.argOf_halfArg e (neg_ne_zero.2 (hζ0 l))

/-- **At a contact of two ordered lines** there is no crossing, and the gap is the difference of the offsets. -/
theorem sheets_facts {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (hord : Below a.pos b.pos ∨ Below b.pos a.pos) (ea : a.arg = logSecants univ a.pos)
    (eb : b.arg = logSecants univ b.pos) (k s t : ℝ) :
    (∀ e, ¬ a.crossesAt b s t e) ∧ ∀ e d, a.signed b k s t e d → d = b.offset - a.offset := by
  refine ⟨fun e => N29_1.no_lifted_cross_of_closed_side ha hb.cont ?_, fun e d h => sheets_gap ha hb hord ea eb h⟩
  rcases hord with h | h
  · left
    rintro _ ⟨x, rfl⟩
    exact (mem_closure_upSet ha).2 (h.up hb x)
  · right
    rintro _ ⟨x, rfl⟩
    exact (mem_closure_downSet ha).2 (h.down hb x)

end IGBlueprint.Lib.N52_1Fin

end

/-! # Two lines from the singularity whose sheets are partitioned do not cross

Deterministic plane topology. `sheets p θ γ m` is the sheet `m` of a line in the logarithmic plane. Write `a m` for the
sheets of the first line and `b` for the sheet `0` of the second. `logPartition (a 0) b (a 1)` puts `b` between `a 0` and
`a 1`. Conclusion: at every contact of `a m` with `b` there is no crossing, and the height gap of `Passage.signed` is the
difference of the two offsets, with no multiple of the period added.

The premise `harc` (no arc of the sheet `0` lies in the sheet `1`) is needed: where the two sheets run along a common arc
no lens lies, and the second line may leave the strip there and cross.

Sketch of a proof. (1) `b` stays in the closed strip between `a 0` and `a 1`. Suppose it is outside during a maximal
interval `(t1, t2)`, say below `a 0`. Every lens has its `b`-interval before `t1` or after `t2`, so `q1 = b t1` and
`q2 = b t2` are common points of `a 0` and `a 1`, and `q1 ≠ q2` by injectivity. By `harc` the lenses are dense along
`a 0`. If `q1` is before `q2` on `a 0`, take a lens `l` between them. If `b` takes `l` before `t1`, the lenses near `q1`
from the left come before `l` also for `b`, and their `b`-times converge to a time at most the start of `l` at which `b`
is at `q1`, against injectivity. If `b` takes `l` after `t2`, argue with the lenses near `q2` from the left. If `q1` is
after `q2`, argue with the other sides.
(2) So `b` is above `a 0` and below `a 1`, hence below `a m` for `m ≥ 1` and above it for `m ≤ 0`: no crossing.
(3) The gap. `f.F` maps the closed side of `a m` which holds `b` to a set on which `arg (F p - F z)` has one continuous
lift away from `p`, because that side without `p` is simply connected. Near the left end the lifts of `a m` and of `b`
agree (both are the principal argument there, and `f.L` is continuous). So `m = n` in `Flattening.branches`.

All definitions below `IGBlueprint.Seeds` are copies, word for word, of definitions of the library, placed in the
namespace `SheetsLight`; the only change is that `x.f y` is written `Ns.f x y` where `f` is one of these copies and
`x` has a type of the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace SheetsLight

open IGBlueprint

/-! ## The ray, as a countable code by compact exits -/

abbrev Ray := ℕ → PlaneRay

def insideCompactly (V U : Window) :=
  IsCompact (closure (points V)) ∧ closure (points V) ⊆ points U

def exitWindow (V U : Window) :=
  0 ∈ points V ∧ IsConnected (points V) ∧ insideCompactly V U

def PlaneRay.exitTime (e : PlaneRay) (V : Window) := sInf {s | e.η s ∉ points V}

def Exhausts (U : Window) (V : ℕ → Window) :=
  (∀ i, exitWindow (V i) U ∧ insideCompactly (V i) (V (i+1))) ∧
  ⋃ i, points (V i) = points U

def exhauster (U : Window) := Classical.epsilon (Exhausts U)

namespace Ray

def endTime (U : Window) (γ : Ray) (n : ℕ) := PlaneRay.exitTime (γ n) (exhauster U n)

def live (U : Window) (γ : Ray) (t : ℝ) := ∃ n, t ≤ endTime U γ n

def atClock (U : Window) (γ : Ray) (t : ℝ) :=
  (γ (sInf {n | t ≤ endTime U γ n})).absolute t

end Ray

def deck (j : ℤ) (w : ℂ) := w + fullTurn * j * Complex.I

def PlaneRay.tipLog (e : PlaneRay) (t : ℝ) :=
  let ξ := cis (-e.U t)
  let B := fun z => if z = 0 then (1 : ℂ) else
    (Real.exp (-t) : ℂ) * z * localCoord (e.inv t) z
  (t : ℂ) + limUnder (𝓝[D] ξ) (logAt D B 0 0) + e.U t * Complex.I

def Ray.logPath (U : Window) (γ : Ray) (t : ℝ) := PlaneRay.tipLog (atClock U γ t) t

def secantDomain (I : Set ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 < p.2}

def liftedSecants (I : Set ℝ) (v : ℝ → ℂ) (a : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry a) (secantDomain I) ∧
    ∀ p ∈ secantDomain I, ArgOf (a p.1 p.2) (v p.2 - v p.1)

/-- Normalization on a simple log-plane traversal. -/
def logSecants (I : Set ℝ) (v : ℝ → ℂ) :=
  Classical.epsilon fun a => liftedSecants I v a ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (v t - v s).arg

structure Passage where
  I : Set ℝ
  pos : ℝ → ℂ
  arg : ℝ → ℝ → ℝ
  offset : ℝ

namespace Passage

def localArc (a : Passage) (s : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ Icc (s-d) (s+d) ⊆ a.I ∧
    ContinuousOn a.pos (Icc (s-d) (s+d)) ∧ InjOn a.pos (Icc (s-d) (s+d)) ∧
    liftedSecants (Icc (s-d) (s+d)) a.pos a.arg

def logLine (U : Window) (γ : Ray) (p : Seed) (θ : ℝ) (j : ℤ) : Passage :=
  let I := {t | Ray.live U γ t}
  let v := deck j ∘ Ray.logPath U γ
  ⟨I,v,logSecants I v,-θ*p.σ - j*p.r⟩

def pairedAt (a b : Passage) (s t : ℝ) :=
  a.localArc s ∧ b.localArc t ∧ a.pos s = b.pos t

end Passage

def sheets (p : Seed) (θ : ℝ) (γ : Ray) := Passage.logLine ⊤ γ p θ

/-! ## Contacts, crossings and height gaps -/

def PairLift (U : Set ℂ) (f : ℂ → ℂ) (L : ℂ → ℂ → ℝ) :=
  ContinuousOn (Function.uncurry L) {z | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2} ∧
  ∀ z ∈ U, ∀ w ∈ U, z ≠ w →
    ArgOf (L z w) ((f w - f z)/(w-z)) ∧ L z w = L w z

/-- The divided-difference lift is on distinct pairs. Existence is
equivalent to positive orientation for plane homeomorphisms. -/
structure Flattening where
  F : ℂ ≃ₜ ℂ
  L : ℂ → ℂ → ℝ

namespace Flattening

def straight (f : Flattening) (a : Passage) (s : ℝ) :=
  PairLift univ f.F f.L ∧ f.F (a.pos s) = 0 ∧
    ∃ N ∈ 𝓝 s, StrictMonoOn (fun t => (f.F (a.pos t)).re) N ∧
      ∀ t ∈ N, (f.F (a.pos t)).im = 0

def height (f : Flattening) (e : Side) (b : Passage) (u : ℝ) :=
  -e.sign * (f.F (b.pos u)).im

def fromSide (f : Flattening) (e : Side) (b : Passage) (t : ℝ) :=
  (∀ᶠ u in 𝓝[<] t, 0 ≤ f.height e b u) ∧ (∃ᶠ u in 𝓝[<] t, 0 < f.height e b u)

def switched (f : Flattening) (e : Side) (b : Passage) (t : ℝ) :=
  (∃ᶠ u in 𝓝[<] t, 0 < f.height e b u) ∧
  (∃ᶠ u in 𝓝[>] t, 0 < f.height e.opp b u)

def angle (f : Flattening) (a : Passage) (s t : ℝ) :=
  a.arg s t + f.L (a.pos s) (a.pos t)

def halfArg (e : Side) (z : ℂ) := e.select (-(star z).arg) z.arg

/-- At a limiting contact the secant may be horizontal. On
the upper (resp. lower) closed half-plane use [0,π] (resp. [-π,0]). -/
def branches (f : Flattening) (e : Side) (a b : Passage) (s t : ℝ) (m n : ℤ) :=
  (∀ᶠ u in 𝓝[>] s, f.angle a s u = fullTurn*m) ∧
  (∀ᶠ u in 𝓝[<] t, f.angle b u t = halfArg e (-f.F (b.pos u)) + fullTurn*n)

def gap (f : Flattening) (e : Side) (a b : Passage) (k s t d : ℝ) :=
  ∃ m n : ℤ, f.branches e a b s t m n ∧
    d = b.offset - a.offset + ((n-m : ℤ) : ℝ)*period k

end Flattening

namespace Passage

def crossesAt (a b : Passage) (s t : ℝ) (e : Side) :=
  a.pairedAt b s t ∧ ∃ f : Flattening, f.straight a s ∧ f.switched e b t

def signed (a b : Passage) (k s t : ℝ) (e : Side) (d : ℝ) :=
  a.pairedAt b s t ∧ ∃ f : Flattening,
    f.straight a s ∧ f.fromSide e b t ∧ f.gap e a b k s t d

end Passage

/-! ## The two sides of a line and the partition of the gap into lenses -/

def Curve.precedes (c : Curve) (x y : Sph) : Prop :=
  x ∈ c.trace ∧ y ∈ c.trace ∧ c.firstTime {x} ≤ c.firstTime {y}

def Curve.between (c : Curve) (x y : Sph) : Curve :=
  c.part (c.firstTime {x}) (c.firstTime {y})

def squeeze (x : ℝ) := 2 * Real.arctan x / π

def packed (z : ℂ) :=
  let x := squeeze z.re
  pt (x + ((1-|x|)*squeeze z.im : ℝ)*Complex.I)

def unpack (x : Sph) : ℂ := Classical.epsilon fun z => packed z = x

namespace Passage

def above (a : Passage) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)}

def below (a : Passage) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)}

def packedLine (a : Passage) :=
  Curve.ofFun fun t => if t ≤ 0 then pt (-1) else if 1 ≤ t then pt 1 else
    packed (a.pos (Real.log (t/(1-t))))

def gapRegion (a c : Passage) := a.above ∩ c.below
def slitRegion (a : Passage) := (insert 0 (Complex.exp '' range a.pos))ᶜ

end Passage

structure Lens where
  dom : Window
  chart : SphereMap
  turn : ℂ → ℂ → ℝ
deriving Inhabited

namespace Lens

def physical (l : Lens) := Complex.exp '' points l.dom
def room (l : Lens) := packed '' points l.dom
def entry (l : Lens) := l.chart (pt 0)
def exit (l : Lens) := l.chart pole
def liftMap (l : Lens) : ℂ → ℂ := unpack ∘ l.chart ∘ pt

def valid (l : Lens) :=
  IsUniformization (pt ∘ unpack ∘ l.chart) half (onSphere l.dom) ∧
  MapsTo l.chart half (packed '' points l.dom) ∧
  ContinuousOn l.chart (closure half) ∧ BijOn l.chart (closure half) (closure l.room) ∧
  PairLift (closure H \ {0}) l.liftMap l.turn

def walls (l : Lens) (p r : Curve) :=
  Curve.precedes p l.entry l.exit ∧ Curve.precedes r l.entry l.exit ∧
  (Curve.between p l.entry l.exit).openTrace = bank l.chart .right ∧
  (Curve.between r l.entry l.exit).openTrace = bank l.chart .left

def incident (l : Lens) (a c : Passage) :=
  l.valid ∧ IsComp (a.gapRegion c) (points l.dom) ∧ l.walls a.packedLine c.packedLine

def crosses (l : Lens) (q : Curve) :=
  Curve.precedes q l.entry l.exit ∧
  (Curve.between q l.entry l.exit).trace = q.trace ∩ closure l.room ∧
  ((Curve.between q l.entry l.exit).openTrace ∩ l.room).Nonempty

end Lens

def logPartition (a b c : Passage) :=
  a.packedLine.Simple ∧ b.packedLine.Simple ∧ c.packedLine.Simple ∧
  BijOn Complex.exp (a.gapRegion c) a.slitRegion ∧
  (∀ U, IsComp (a.gapRegion c) U →
    IsComp a.slitRegion (Complex.exp '' U) ∧
    ∃ l : Lens, l.incident a c ∧ points l.dom = U) ∧
  (∀ l : Lens, l.incident a c → l.crosses b.packedLine) ∧
  ∀ l j : Lens, l.incident a c → j.incident a c →
    Curve.precedes a.packedLine l.exit j.entry →
    Curve.precedes c.packedLine l.exit j.entry ∧ Curve.precedes b.packedLine l.exit j.entry

/-! ## The lemma -/

/-- A line in the logarithmic plane which starts at the singularity, with its secant argument
normalised there. -/
def LineFacts (a : Passage) : Prop :=
  a.I = univ ∧ Continuous a.pos ∧ Function.Injective a.pos ∧
    Tendsto (fun t => (a.pos t).re) atBot atBot ∧ Tendsto (fun t => (a.pos t).re) atTop atTop ∧
    liftedSecants univ a.pos a.arg ∧
    ∀ t, ∀ᶠ s in atBot, a.arg s t = (a.pos t - a.pos s).arg

/-- At every contact of `a` and `c`: no crossing, and the height gap is the difference of the
offsets, with no multiple of the period added. -/
def SheetFacts (a c : Passage) (k : ℝ) : Prop :=
  ∀ s ∈ a.I, ∀ t ∈ c.I, a.pos s = c.pos t →
    (∀ e, ¬ a.crossesAt c s t e) ∧
    (∀ e d, a.signed c k s t e d → d = c.offset - a.offset)

/-! ## Transfer to the types of the library -/

def toP (a : Passage) : IGBlueprint.Passage := ⟨a.I, a.pos, a.arg, a.offset⟩

def toL (l : Lens) : IGBlueprint.Lens := ⟨l.dom, l.chart, l.turn⟩

def ofL (l : IGBlueprint.Lens) : Lens := ⟨l.dom, l.chart, l.turn⟩

def toF (f : Flattening) : IGBlueprint.Flattening := ⟨f.F, f.L⟩

theorem packed_same : packed = IGBlueprint.packed := rfl

theorem unpack_same : unpack = IGBlueprint.unpack := rfl

theorem packedLine_same (a : Passage) : a.packedLine = (toP a).packedLine := rfl

theorem gapRegion_same (a c : Passage) : a.gapRegion c = (toP a).gapRegion (toP c) := rfl

theorem logSecants_same : logSecants = IGBlueprint.logSecants := rfl

theorem valid_iff (l : Lens) : l.valid ↔ (toL l).valid := Iff.rfl

theorem walls_iff (l : Lens) (p r : Curve) : l.walls p r ↔ (toL l).walls p r := Iff.rfl

theorem incident_iff (l : Lens) (a c : Passage) : l.incident a c ↔ (toL l).incident (toP a) (toP c) :=
  ⟨fun h => ⟨(valid_iff l).1 h.1, h.2.1, (walls_iff l _ _).1 h.2.2⟩,
    fun h => ⟨(valid_iff l).2 h.1, h.2.1, (walls_iff l _ _).2 h.2.2⟩⟩

theorem crosses_iff (l : Lens) (q : Curve) : l.crosses q ↔ (toL l).crosses q := Iff.rfl

theorem part_of {a b c : Passage} (h : logPartition a b c) :
    IGBlueprint.logPartition (toP a) (toP b) (toP c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, fun U hU => ?_, fun l hl => ?_, fun l j hl hj hp => ?_⟩
  · obtain ⟨k1, l, k2, k3⟩ := h5 U hU
    exact ⟨k1, toL l, (incident_iff l a c).1 k2, k3⟩
  · exact (crosses_iff (ofL l) _).1 (h6 (ofL l) ((incident_iff (ofL l) a c).2 hl))
  · exact h7 (ofL l) (ofL j) ((incident_iff (ofL l) a c).2 hl) ((incident_iff (ofL j) a c).2 hj) hp

theorem crosses_of {a b : Passage} {s t : ℝ} {e : Side} (h : a.crossesAt b s t e) :
    (toP a).crossesAt (toP b) s t e := by
  obtain ⟨hp, f, hf, hs⟩ := h
  exact ⟨hp, toF f, hf, hs⟩

theorem signed_of {a b : Passage} {k s t d : ℝ} {e : Side} (h : a.signed b k s t e d) :
    (toP a).signed (toP b) k s t e d := by
  obtain ⟨hp, f, hf, hs, hg⟩ := h
  exact ⟨hp, toF f, hf, hs, hg⟩

theorem proper_of {a : Passage} (h : LineFacts a) : IGBlueprint.Lib.N29_1.ProperLine (toP a).pos :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem sheets_arg {p : Seed} {θ : ℝ} {γ : Ray} {m : ℤ} (h : LineFacts (sheets p θ γ m)) :
    (toP (sheets p θ γ m)).arg = IGBlueprint.logSecants univ (toP (sheets p θ γ m)).pos := by
  have e : (sheets p θ γ m).arg = logSecants (sheets p θ γ m).I (sheets p θ γ m).pos := rfl
  rw [h.1] at e
  exact e

theorem sheets_pos (p : Seed) (θ : ℝ) (γ : Ray) (m : ℤ) :
    (toP (sheets p θ γ m)).pos = IGBlueprint.deck m ∘ (toP (sheets p θ γ 0)).pos := by
  funext t
  show Ray.logPath ⊤ γ t + (fullTurn : ℂ) * (m : ℂ) * Complex.I =
    (Ray.logPath ⊤ γ t + (fullTurn : ℂ) * ((0 : ℤ) : ℂ) * Complex.I) + (fullTurn : ℂ) * (m : ℂ) * Complex.I
  rw [Int.cast_zero]
  ring

theorem sheets_apart (p : Seed) (hp : p.good) (hk : p.q < 4) (θ : Fin 2 → ℝ) (γ : Fin 2 → Ray)
    (hθ : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (h0 : ∀ m, LineFacts (sheets p (θ 0) (γ 0) m))
    (h1 : ∀ m, LineFacts (sheets p (θ 1) (γ 1) m))
    (hlog : logPartition (sheets p (θ 0) (γ 0) 0) (sheets p (θ 1) (γ 1) 0)
      (sheets p (θ 0) (γ 0) 1))
    (harc : ∀ s u : ℝ, s < u →
      ¬ (sheets p (θ 0) (γ 0) 0).pos '' Icc s u ⊆ range (sheets p (θ 0) (γ 0) 1).pos) :
    ∀ m, SheetFacts (sheets p (θ 0) (γ 0) m) (sheets p (θ 1) (γ 1) 0) p.q := by
  have hA0 := proper_of (h0 0)
  have hB := proper_of (h1 0)
  have hc := sheets_pos p (θ 0) (γ 0) 1
  obtain ⟨b1, b2⟩ := IGBlueprint.Lib.N29_7Fin.sheets_strip hA0 hB hc (part_of hlog) harc
  rw [hc] at b2
  have hs := b1.trans b2
  intro m s _ t _ hst
  have hord : IGBlueprint.Lib.N29_5Fin.Below (toP (sheets p (θ 0) (γ 0) m)).pos (toP (sheets p (θ 1) (γ 1) 0)).pos ∨
      IGBlueprint.Lib.N29_5Fin.Below (toP (sheets p (θ 1) (γ 1) 0)).pos (toP (sheets p (θ 0) (γ 0) m)).pos := by
    rw [sheets_pos p (θ 0) (γ 0) m]
    rcases le_or_gt m 0 with h | h
    · left
      have h2 := IGBlueprint.Lib.N29_5Fin.below_deck hA0 hs h
      rw [IGBlueprint.Lib.N29_5Fin.deck_zero_comp] at h2
      exact h2.trans b1
    · right
      exact b2.trans (IGBlueprint.Lib.N29_5Fin.below_deck hA0 hs (show (1 : ℤ) ≤ m from h))
  have key := IGBlueprint.Lib.N52_1Fin.sheets_facts (proper_of (h0 m)) hB hord (sheets_arg (h0 m)) (sheets_arg (h1 0)) p.q s t
  exact ⟨fun e h => key.1 e (crosses_of h), fun e d h => key.2 e d (signed_of h)⟩

end SheetsLight

