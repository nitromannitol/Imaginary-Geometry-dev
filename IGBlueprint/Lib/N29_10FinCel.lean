import IGBlueprint.Lib.N29_10FinLac

/-!
# Node 29.10: the cell around a wall point which is no contact, and its lens

`cell_lower`, `cell_upper`: a point of one wall which is not on the other wall lies on the open side of a cell. `lens_of_cell`:
every cell is an incident lens with entry and exit at its ends. `wall_frontier`: the walls project into the boundary of the
physical component. `lens_bounded`: with a finite closing the component is bounded.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_10Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_5Fin

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- The contacts of the two walls, in the clocks of the compactified lines. -/
def Con (f g : ℝ → ℂ) : Set (ℝ × ℝ) := {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ lineArc f p.1 = lineArc g p.2}

theorem isCompact_Con (hf : ProperLine f) (hg : ProperLine g) : IsCompact (Con f g) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => lineArc f p.1 - lineArc g p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((lineArc_continuousOn hf).comp continuous_fst.continuousOn fun p hp => hp.1).sub
      ((lineArc_continuousOn hg).comp continuous_snd.continuousOn fun p hp => hp.2)
  have h1 := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) (isClosed_singleton (x := (0 : ℂ)))
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (t := Con f g) ?_ fun p hp => hp.1
  convert h1 using 1
  ext p
  simp [Con, sub_eq_zero]

theorem zero_Con : ((0 : ℝ), (0 : ℝ)) ∈ Con f g :=
  ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by rw [lineArc_zero, lineArc_zero]⟩

theorem one_Con : ((1 : ℝ), (1 : ℝ)) ∈ Con f g :=
  ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩, by rw [lineArc_one, lineArc_one]⟩

/-- No contact lies over the open upper side of a cell. -/
theorem free_upper (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (h : Cell f g s₀ s₁ t₀ t₁) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo t₀ t₁) : lineArc f s ≠ lineArc g t := fun he => by
  have htI := h.tIcc (Ioo_subset_Icc_self ht)
  have h1 := (contact_lt_iff hf hg hfg h.s0I h.t0I hs htI h.opening he).2 ht.1
  have h2 := (contact_lt_iff hf hg hfg hs htI h.s1I h.t1I he h.closing).2 ht.2
  exact h.free s ⟨h1, h2⟩ t htI he

/-- **The cell at a point of the lower wall.** -/
theorem cell_lower (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, lineArc f τ ≠ lineArc g t) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ τ ∈ Ioo s₀ s₁ := by
  have hK := isCompact_Con hf hg
  obtain ⟨p, hp, hpm⟩ := (hK.inter_right (isClosed_le continuous_fst (continuous_const (y := τ)))).exists_isMaxOn
    ⟨_, zero_Con, hτ.1.le⟩ continuous_fst.continuousOn
  obtain ⟨q, hq, hqm⟩ := (hK.inter_right (isClosed_le (continuous_const (y := τ)) continuous_fst)).exists_isMinOn
    ⟨_, one_Con, hτ.2.le⟩ continuous_fst.continuousOn
  have h1 : p.1 < τ := lt_of_le_of_ne hp.2 fun h => hn _ hp.1.1.2 (h ▸ hp.1.2)
  have h2 : τ < q.1 := lt_of_le_of_ne hq.2 fun h => hn _ hq.1.1.2 (h ▸ hq.1.2)
  refine ⟨p.1, q.1, p.2, q.2, ⟨hp.1.1.1.1, h1.trans h2, hq.1.1.1.2, hp.1.1.2.1, contact_lt hf hg hfg hp.1.1.1 hp.1.1.2
    hq.1.1.1 hq.1.1.2 hp.1.2 hq.1.2 (h1.trans h2), hq.1.1.2.2, hp.1.2, hq.1.2, fun s hs t ht he => ?_⟩, h1, h2⟩
  have hc : (s, t) ∈ Con f g := ⟨⟨⟨hp.1.1.1.1.trans hs.1.le, hs.2.le.trans hq.1.1.1.2⟩, ht⟩, he⟩
  rcases le_total s τ with h3 | h3
  · exact absurd (hpm (show (s, t) ∈ _ from ⟨hc, h3⟩) : s ≤ p.1) (not_le.2 hs.1)
  · exact absurd (hqm (show (s, t) ∈ _ from ⟨hc, h3⟩) : q.1 ≤ s) (not_le.2 hs.2)

/-- **The cell at a point of the upper wall.** -/
theorem cell_upper (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g τ) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ τ ∈ Ioo t₀ t₁ := by
  have hK := isCompact_Con hf hg
  obtain ⟨p, hp, hpm⟩ := (hK.inter_right (isClosed_le continuous_snd (continuous_const (y := τ)))).exists_isMaxOn
    ⟨_, zero_Con, hτ.1.le⟩ continuous_snd.continuousOn
  obtain ⟨q, hq, hqm⟩ := (hK.inter_right (isClosed_le (continuous_const (y := τ)) continuous_snd)).exists_isMinOn
    ⟨_, one_Con, hτ.2.le⟩ continuous_snd.continuousOn
  have h1 : p.2 < τ := lt_of_le_of_ne hp.2 fun h => hn _ hp.1.1.1 (h ▸ hp.1.2)
  have h2 : τ < q.2 := lt_of_le_of_ne hq.2 fun h => hn _ hq.1.1.1 (h ▸ hq.1.2)
  have h3 : p.1 < q.1 := (contact_lt_iff hf hg hfg hp.1.1.1 hp.1.1.2 hq.1.1.1 hq.1.1.2 hp.1.2 hq.1.2).2 (h1.trans h2)
  refine ⟨p.1, q.1, p.2, q.2, ⟨hp.1.1.1.1, h3, hq.1.1.1.2, hp.1.1.2.1, h1.trans h2, hq.1.1.2.2, hp.1.2, hq.1.2,
    fun s hs t ht he => ?_⟩, h1, h2⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hp.1.1.1.1.trans hs.1.le, hs.2.le.trans hq.1.1.1.2⟩
  have hc : (s, t) ∈ Con f g := ⟨⟨hsI, ht⟩, he⟩
  have h4 := contact_lt hf hg hfg hp.1.1.1 hp.1.1.2 hsI ht hp.1.2 he hs.1
  have h5 := contact_lt hf hg hfg hsI ht hq.1.1.1 hq.1.1.2 he hq.1.2 hs.2
  rcases le_total t τ with h6 | h6
  · exact absurd (hpm (show (s, t) ∈ _ from ⟨hc, h6⟩) : t ≤ p.2) (not_le.2 h4)
  · exact absurd (hqm (show (s, t) ∈ _ from ⟨hc, h6⟩) : q.2 ≤ t) (not_le.2 h5)

variable {a c : Passage}

/-- **The lens of a cell.** -/
theorem lens_of_cell (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos) (hac : Below a.pos c.pos)
    (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) :
    ∃ l : Lens, l.incident a c ∧ l.entry = pt (lineArc a.pos s₀) ∧ l.exit = pt (lineArc a.pos s₁) ∧
      points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  obtain ⟨w, hw⟩ := (InteractingSLE.WangWu.JordanSides (h.jordan ha hC)).2.2.2.1
  obtain ⟨z, hz, rfl⟩ := h.inside_gap ha hC hac hw
  obtain ⟨l, hl, hd⟩ := exists_incident ha hc hac (show z ∈ a.gapRegion c from hz)
  have hd' : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := hd.trans (h.comp_eq ha hC hac hw)
  obtain ⟨s₀', s₁', t₀', t₁', h', hen, hex, hroom⟩ := cell_of_incident ha hc hac hl
  have e : jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) = jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') := by
    have h1 : l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := by
      show packed '' points l.dom = _
      have : (packed : ℂ → Sph) = pt ∘ pk := rfl
      rw [this, image_comp, hd', image_preimage_eq_iff.2 (range_pk ▸ h.inside_Diam)]
    exact (Function.Injective.image_injective (OnePoint.coe_injective (X := ℂ))) (h1.symm.trans hroom)
  have m0 := h'.mem_times ha ha hC (Below.refl _) hac h'.s0I h'.s1I h'.slt rfl rfl h.s0I (e ▸ h.loop_closure ha hC h.open_mem)
  have m1 := h'.mem_times ha ha hC (Below.refl _) hac h'.s0I h'.s1I h'.slt rfl rfl h.s1I (e ▸ h.loop_closure ha hC h.close_mem)
  have n0 := h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl h'.s0I
    (e ▸ h'.loop_closure ha hC h'.open_mem)
  have n1 := h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl h'.s1I
    (e ▸ h'.loop_closure ha hC h'.close_mem)
  exact ⟨l, hl, by rw [hen, le_antisymm m0.1 n0.1], by rw [hex, le_antisymm n1.2 m1.2], hd'⟩

/-- **The walls project into the boundary of the component.** -/
theorem wall_frontier (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos) (hac : Below a.pos c.pos)
    (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) {l : Lens} (hl : l.incident a c)
    (hd : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) {z : ℂ}
    (hz : pk z ∈ loop a.pos c.pos s₀ s₁ t₀ t₁) {x : ℝ} (hx : Complex.exp z = Complex.exp (a.pos x)) :
    Complex.exp z ∈ frontier l.physical := by
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  refine ⟨?_, fun hi => ?_⟩
  · have h1 : z ∈ closure (points l.dom) := by
      rw [hd]
      exact isOpenMap_pk.preimage_closure_subset_closure_preimage (h.loop_closure ha hC hz)
    exact image_closure_subset_closure_image Complex.continuous_exp ⟨z, h1, rfl⟩
  · obtain ⟨w, hw, he⟩ := interior_subset hi
    have hw' : w ∈ Gap a.pos (deck 1 ∘ a.pos) := by
      obtain ⟨y, -, hy⟩ := hl.2.1
      rw [hy] at hw
      have h2 := connectedComponentIn_subset _ _ hw
      rw [← hc]; exact h2
    exact (bijOn_gap ha (hc ▸ hac)).mapsTo hw' (mem_insert_of_mem _ ⟨a.pos x, ⟨x, rfl⟩, (he.trans hx).symm⟩)

/-- **With a finite closing the component is bounded.** -/
theorem lens_bounded (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos)
    (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) {l : Lens}
    (hd : points l.dom = pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) (h1 : s₁ < 1) :
    Bornology.IsBounded l.physical := by
  have hC : ProperLine c.pos := hc ▸ properLine_deck ha 1
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht1 : t₁ < 1 := lt_of_le_of_ne h.t1 fun he => by
    have h2 := h.closing
    rw [he, lineArc_one, ← lineArc_one (f := a.pos)] at h2
    exact h1.ne (lineArc_injOn ha h.s1I i1 h2)
  have hn : (1 : ℂ) ∉ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [InteractingSLE.WangWu.closure_jordanIn (h.jordan ha hC)]
    rintro (h2 | ⟨x, hx, h2⟩ | ⟨x, hx, h2⟩)
    · exact one_notMem_Diam (h.inside_Diam h2)
    · rw [← lineArc_one (f := a.pos)] at h2
      exact absurd (lineArc_injOn ha (h.sIcc hx) i1 h2) (hx.2.trans_lt h1).ne
    · rw [← lineArc_one (f := c.pos)] at h2
      exact absurd (lineArc_injOn hC (h.tIcc hx) i1 h2) (hx.2.trans_lt ht1).ne
  have hM : ∃ M : ℝ, ∀ z ∈ points l.dom, z.re ≤ M := by
    by_contra! hall
    choose z hz hzM using fun n : ℕ => hall n
    have h2 : Tendsto (fun n => (z n).re) atTop atTop := tendsto_atTop_mono (fun n => (hzM n).le) tendsto_natCast_atTop_atTop
    exact hn (mem_closure_of_tendsto (tendsto_pk_right h2) (Eventually.of_forall fun n => by
      have h3 := hz n
      rw [hd] at h3
      exact h3))
  obtain ⟨M, hM⟩ := hM
  refine isBounded_iff_forall_norm_le.2 ⟨Real.exp M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 (hM z hz)

end IGBlueprint.Lib.N29_10Fin
