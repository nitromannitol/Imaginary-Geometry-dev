import IGBlueprint.Lib.N54_2FinLin

/-!
# Node 54.2: the lens at a point of the ray

`right_point`: a point of the ray which is not on the next sheet is inside the right wall of a cell, and `left_point`: a
point of the next sheet which is not on the ray is inside the left wall of a cell. `cell_lens`: the same for the walls of
an incident lens.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo

variable {f g : ℝ → ℂ}

/-- The two neighbours of a point in a compact set. -/
theorem neighbours {S : Set ℝ} (hS : IsCompact S) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxS : x ∉ S) : ∃ a ∈ S, ∃ b ∈ S, a < x ∧ x < b ∧ ∀ y ∈ Ioo a b, y ∉ S := by
  obtain ⟨a, ha, hmax⟩ := (hS.inter_right (isClosed_Iic (a := x))).exists_isGreatest ⟨0, h0, hx.1⟩
  obtain ⟨b, hb, hmin⟩ := (hS.inter_right (isClosed_Ici (a := x))).exists_isLeast ⟨1, h1, hx.2⟩
  have hax : a < x := lt_of_le_of_ne ha.2 fun h => hxS (h ▸ ha.1)
  have hxb : x < b := lt_of_le_of_ne hb.2 fun h => hxS (h ▸ hb.1)
  refine ⟨a, ha.1, b, hb.1, hax, hxb, fun y hy hyS => ?_⟩
  rcases le_total y x with h | h
  · exact absurd (hmax ⟨hyS, h⟩) (not_le.2 hy.1)
  · exact absurd (hmin ⟨hyS, h⟩) (not_le.2 hy.2)

/-- The contacts are compact. -/
theorem contacts_compact (hf : ProperLine f) (hg : ProperLine g) :
    IsCompact {q : ℝ × ℝ | q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ lineArc f q.1 = lineArc g q.2} := by
  have hIc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hu2 : ContinuousOn (fun p : ℝ × ℝ => lineArc f p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (lineArc_continuousOn hf).comp continuous_fst.continuousOn fun p hp => hp.1
  have hv2 : ContinuousOn (fun p : ℝ × ℝ => lineArc g p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (lineArc_continuousOn hg).comp continuous_snd.continuousOn fun p hp => hp.2
  exact hIc.of_isClosed_subset ((hu2.prodMk hv2).preimage_isClosed_of_isClosed hIc.isClosed
    (isClosed_eq continuous_fst continuous_snd)) fun p hp => hp.1

/-- The cell at a point of the lower line which is not a contact. -/
theorem cell_right (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, lineArc f x ≠ lineArc g t) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ x ∈ Ioo s₀ s₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨_, ⟨⟨s₀, t₀⟩, ⟨⟨hs₀, ht₀⟩, e₀⟩, rfl⟩, _, ⟨⟨s₁, t₁⟩, ⟨⟨hs₁, ht₁⟩, e₁⟩, rfl⟩, h1, h2, h3⟩ :=
    neighbours ((contacts_compact hf hg).image continuous_fst) ⟨(0, 0), ⟨⟨h01, h01⟩, by simp [lineArc_zero]⟩, rfl⟩
      ⟨(1, 1), ⟨⟨h11, h11⟩, by simp [lineArc_one]⟩, rfl⟩ hx (by rintro ⟨⟨s, t⟩, ⟨⟨-, ht⟩, he⟩, rfl⟩; exact hn t ht he)
  exact ⟨s₀, s₁, t₀, t₁, ⟨hs₀.1, h1.trans h2, hs₁.2, ht₀.1, contact_lt hf hg hfg hs₀ ht₀ hs₁ ht₁ e₀ e₁ (h1.trans h2), ht₁.2,
    e₀, e₁, fun s hs t ht he => h3 s hs ⟨(s, t), ⟨⟨⟨hs₀.1.trans hs.1.le, hs.2.le.trans hs₁.2⟩, ht⟩, he⟩, rfl⟩⟩, h1, h2⟩

/-- The cell at a point of the upper line which is not a contact. -/
theorem cell_left (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g x) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ x ∈ Ioo t₀ t₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨_, ⟨⟨s₀, t₀⟩, ⟨⟨hs₀, ht₀⟩, e₀⟩, rfl⟩, _, ⟨⟨s₁, t₁⟩, ⟨⟨hs₁, ht₁⟩, e₁⟩, rfl⟩, h1, h2, h3⟩ :=
    neighbours ((contacts_compact hf hg).image continuous_snd) ⟨(0, 0), ⟨⟨h01, h01⟩, by simp [lineArc_zero]⟩, rfl⟩
      ⟨(1, 1), ⟨⟨h11, h11⟩, by simp [lineArc_one]⟩, rfl⟩ hx (by rintro ⟨⟨s, t⟩, ⟨⟨hs, -⟩, he⟩, rfl⟩; exact hn s hs he)
  have hiff := fun {s s' t t' : ℝ} => contact_lt_iff hf hg hfg (s := s) (s' := s') (t := t) (t' := t')
  have hs : s₀ < s₁ := (hiff hs₀ ht₀ hs₁ ht₁ e₀ e₁).2 (h1.trans h2)
  refine ⟨s₀, s₁, t₀, t₁, ⟨hs₀.1, hs, hs₁.2, ht₀.1, h1.trans h2, ht₁.2, e₀, e₁, fun s hs' t ht he => ?_⟩, h1, h2⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.trans hs'.1.le, hs'.2.le.trans hs₁.2⟩
  exact h3 t ⟨(hiff hs₀ ht₀ hsI ht e₀ he).1 hs'.1, (hiff hsI ht hs₁ ht₁ he e₁).1 hs'.2⟩ ⟨(s, t), ⟨⟨hsI, ht⟩, he⟩, rfl⟩

/-- Two cells with a common point have the same inside. -/
theorem inside_eq (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}
    (h : Cell f g s₀ s₁ t₀ t₁) (h' : Cell f g s₀' s₁' t₀' t₁') {z : ℂ} (hz : pk z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁))
    (hz' : pk z ∈ jordanIn (loop f g s₀' s₁' t₀' t₁')) :
    jordanIn (loop f g s₀ s₁ t₀ t₁) = jordanIn (loop f g s₀' s₁' t₀' t₁') := by
  have e := (h.comp_eq hf hg hfg hz).symm.trans (h'.comp_eq hf hg hfg hz')
  have e2 := congrArg (image pk) e
  rwa [image_preimage_eq_iff.2 (range_pk ▸ h.inside_Diam), image_preimage_eq_iff.2 (range_pk ▸ h'.inside_Diam)] at e2

/-- A point inside a cell. -/
theorem exists_inside (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s₀ s₁ t₀ t₁ : ℝ}
    (h : Cell f g s₀ s₁ t₀ t₁) : ∃ z ∈ Gap f g, pk z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁) := by
  obtain ⟨w, hw⟩ : (jordanIn (loop f g s₀ s₁ t₀ t₁)).Nonempty :=
    closure_nonempty_iff.1 ⟨_, h.loop_closure hf hg h.open_mem⟩
  obtain ⟨z, hz, rfl⟩ := h.inside_gap hf hg hfg hw
  exact ⟨z, hz, hw⟩

/-- A real point of a line which is on another line, in the coordinates of the arcs. -/
theorem arc_ne {x : ℝ} (h : f x ∉ range g) : ∀ t ∈ Icc (0 : ℝ) 1, lineArc f (il x) ≠ lineArc g t := fun t ht he => by
  have h1 := mem_Ioo_of_Diam ht (he ▸ lineArc_mem (il_mem x))
  rw [lineArc_mid (il_mem x), lineArc_mid h1, lt_il] at he
  exact h ⟨_, (pk_injective he).symm⟩

/-- **A point of the lower line which is not a contact.** -/
theorem right_point (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {x : ℝ} (h : f x ∉ range g) :
    ∃ z ∈ Gap f g, ∀ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ → pk z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁) → il x ∈ Ioo s₀ s₁ := by
  have hx := Ioo_subset_Icc_self (il_mem x)
  have hn := arc_ne h
  obtain ⟨s₀, s₁, t₀, t₁, C, hxC⟩ := cell_right hf hg hfg hx hn
  obtain ⟨z, hz, hzJ⟩ := exists_inside hf hg hfg C
  refine ⟨z, hz, fun s₀' s₁' t₀' t₁' C' hz' => ?_⟩
  have h1 : lineArc f (il x) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) :=
    C.loop_closure hf hg (Or.inl ⟨_, Ioo_subset_Icc_self hxC, rfl⟩)
  rw [inside_eq hf hg hfg C C' hzJ hz'] at h1
  have h2 := C'.mem_times hf hf hg (Below.refl _) hfg C'.s0I C'.s1I C'.slt rfl rfl hx h1
  exact ⟨lt_of_le_of_ne h2.1 fun e => hn _ C'.t0I (e ▸ C'.opening), lt_of_le_of_ne h2.2 fun e => hn _ C'.t1I (e ▸ C'.closing)⟩

/-- **A point of the upper line which is not a contact.** -/
theorem left_point (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {x : ℝ} (h : g x ∉ range f) :
    ∃ z ∈ Gap f g, ∀ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ → pk z ∈ jordanIn (loop f g s₀ s₁ t₀ t₁) → il x ∈ Ioo t₀ t₁ := by
  have hx := Ioo_subset_Icc_self (il_mem x)
  have hn := arc_ne h
  obtain ⟨s₀, s₁, t₀, t₁, C, hxC⟩ := cell_left hf hg hfg hx fun s hs he => hn s hs he.symm
  obtain ⟨z, hz, hzJ⟩ := exists_inside hf hg hfg C
  refine ⟨z, hz, fun s₀' s₁' t₀' t₁' C' hz' => ?_⟩
  have h1 : lineArc g (il x) ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) :=
    C.loop_closure hf hg (Or.inr ⟨_, Ioo_subset_Icc_self hxC, rfl⟩)
  rw [inside_eq hf hg hfg C C' hzJ hz'] at h1
  have h2 := C'.mem_times hf hg hg hfg (Below.refl _) C'.t0I C'.t1I C'.tlt C'.opening.symm C'.closing.symm hx h1
  exact ⟨lt_of_le_of_ne h2.1 fun e => hn _ C'.s0I (e ▸ C'.opening.symm),
    lt_of_le_of_ne h2.2 fun e => hn _ C'.s1I (e ▸ C'.closing.symm)⟩

/-- **The walls of an incident lens.** -/
theorem cell_lens {p : Seed} {θ : ℝ} {a : PlaneRay} (ha : Fine a) (hb : Below a.tipLog (deck 1 ∘ a.tipLog)) {l : Lens}
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) :
    ∃ s₀ s₁ t₀ t₁, Cell a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁ ∧
      (∀ z ∈ points l.dom, pk z ∈ jordanIn (loop a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁)) ∧
      (∀ x, il x ∈ Ioo s₀ s₁ → ∃ y : ℝ, 0 < y ∧ l.liftMap y = a.tipLog x) ∧
      ∀ x, il x ∈ Ioo t₀ t₁ → ∃ y : ℝ, y < 0 ∧ l.liftMap y = deck 1 (a.tipLog x) := by
  have ea := sheet_zero ha p θ
  have ec := (sheet_line ha p θ 1).2.1
  set A := sheets p θ a.sequence 0
  set B := sheets p θ a.sequence 1
  have hA : ProperLine A.pos := ea ▸ ha.line
  have hB : ProperLine B.pos := ec ▸ N29_2.properLine_deck ha.line 1
  obtain ⟨s₀, s₁, t₀, t₁, C, hen, hex, hroom⟩ := cell_of_incident hA (by rw [ea, ec]) (by rw [ea, ec]; exact hb) hl
  have hv := hl.1
  have hw := hl.2.2
  have hee := entry_ne_exit hv
  obtain ⟨a₀, a₁, a1, a2, a3, a4, a5, a6⟩ := wall_times hA hee hw.1 hw.2.2.1
  obtain ⟨b₀, b₁, b1, b2, b3, b4, b5, b6⟩ := wall_times hB hee hw.2.1 hw.2.2.2
  have i1 : a₀ = s₀ := lineArc_injOn hA ⟨a1, a2.le.trans a3⟩ C.s0I (OnePoint.coe_injective (a4.symm.trans hen))
  have i2 : a₁ = s₁ := lineArc_injOn hA ⟨a1.trans a2.le, a3⟩ C.s1I (OnePoint.coe_injective (a5.symm.trans hex))
  have i3 : b₀ = t₀ := lineArc_injOn hB ⟨b1, b2.le.trans b3⟩ C.t0I
    ((OnePoint.coe_injective (b4.symm.trans hen)).trans C.opening)
  have i4 : b₁ = t₁ := lineArc_injOn hB ⟨b1.trans b2.le, b3⟩ C.t1I
    ((OnePoint.coe_injective (b5.symm.trans hex)).trans C.closing)
  subst i1 i2 i3 i4
  obtain ⟨L, -⟩ := exists_cellmap ha p θ hl
  have key : ∀ {q : ℝ → ℂ} {u v : ℝ} {e : Side}, bank l.chart e = pt '' (lineArc q '' Ioo u v) → ∀ x, il x ∈ Ioo u v →
      ∃ y ∈ e.ray, l.liftMap (y : ℝ) = q x := fun {q u v e} hbk x hx => by
    have h1 : pt (lineArc q (il x)) ∈ bank l.chart e := hbk ▸ ⟨_, ⟨_, hx, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := h1
    refine ⟨y, hy, ?_⟩
    have hy0 : (y : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH y, fun h => by
      have h0 : y = 0 := by simpa using h
      rw [h0] at hy; simp [Side.ray] at hy⟩
    have h2 := L.chart _ hy0
    rw [show l.chart (pt (y : ℂ)) = pt (lineArc q (il x)) from he, lineArc_mid (il_mem x), lt_il] at h2
    exact (pk_injective (OnePoint.coe_injective h2)).symm
  rw [← ec, ← ea]
  refine ⟨a₀, a₁, b₀, b₁, C, fun z hz => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : pt (pk z) ∈ l.room := ⟨z, hz, rfl⟩
    rw [hroom] at h1
    obtain ⟨w, hw, he⟩ := h1
    exact OnePoint.coe_injective he ▸ hw
  · obtain ⟨y, hy, he⟩ := key a6 x hx
    exact ⟨y, mem_ray.1.1 hy, he⟩
  · obtain ⟨y, hy, he⟩ := key b6 x hx
    exact ⟨y, mem_ray.2.1 hy, by rw [he, ec, ea]; rfl⟩

end IGBlueprint.Lib.N54_2Fin
