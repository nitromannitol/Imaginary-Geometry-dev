import IGBlueprint.Lib.N40_4FinOrd

/-!
# Node 40.4: the gap between two lines which do not meet, and between two lines which meet far out on both sides

`gap_connected`: without contacts the gap is connected. `gap_compact`: with contacts far out on both sides every component of
the gap has a compact closure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- An equality of the packed lines at an inner time is a contact. -/
theorem contact_of {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : lineArc f s = lineArc g t) :
    t ∈ Ioo (0 : ℝ) 1 ∧ f (lt s) = g (lt t) := by
  have h1 : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (h ▸ lineArc_mem hs)
  rw [lineArc_mid hs, lineArc_mid h1] at h
  exact ⟨h1, pk_injective h⟩

theorem cell_full (h : Cell f g s₀ s₁ t₀ t₁) (hf : ProperLine f) (hg : ProperLine g) (hZ : range f ∩ range g = ∅) :
    s₀ = 0 ∧ s₁ = 1 ∧ t₀ = 0 ∧ t₁ = 1 := by
  have no : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, lineArc f s ≠ lineArc g t := fun s hs t ht e =>
    eq_empty_iff_forall_notMem.1 hZ (f (lt s)) ⟨⟨_, rfl⟩, ⟨lt t, (contact_of hs ht e).2.symm⟩⟩
  have e0 : s₀ = 0 := by
    by_contra h0
    exact no s₀ ⟨lt_of_le_of_ne h.s0 (Ne.symm h0), h.slt.trans_le h.s1⟩ t₀ h.t0I h.opening
  have e1 : s₁ = 1 := by
    by_contra h0
    exact no s₁ ⟨h.s0.trans_lt h.slt, lt_of_le_of_ne h.s1 h0⟩ t₁ h.t1I h.closing
  refine ⟨e0, e1, ?_, ?_⟩
  · refine lineArc_injOn hg h.t0I ⟨le_rfl, zero_le_one⟩ ?_
    rw [← h.opening, e0, lineArc_zero, lineArc_zero]
  · refine lineArc_injOn hg h.t1I ⟨zero_le_one, le_rfl⟩ ?_
    rw [← h.closing, e1, lineArc_one, lineArc_one]

/-- **Two lines which do not meet have a connected gap.** -/
theorem gap_connected (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (hZ : range f ∩ range g = ∅)
    (hn : (Gap f g).Nonempty) : IsConnected (Gap f g) := by
  obtain ⟨z, hz⟩ := hn
  have key : ∀ w ∈ Gap f g, connectedComponentIn (Gap f g) w = pk ⁻¹' jordanIn (loop f g 0 1 0 1) := fun w hw => by
    obtain ⟨s₀, s₁, t₀, t₁, h, hin, -⟩ := exists_cell hf hg hfg hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := cell_full h hf hg hZ
    exact h.comp_eq hf hg hfg hin
  have e : connectedComponentIn (Gap f g) z = Gap f g := (connectedComponentIn_subset _ _).antisymm fun w hw => by
    rw [key z hz, ← key w hw]; exact mem_connectedComponentIn hw
  rw [← e]
  exact isConnected_connectedComponentIn_iff.2 hz

/-- A contact far to the left lies before each inner time. -/
theorem contact_left (hf : ProperLine f) (hZ : atBothEnds (range f ∩ range g)) {x : ℝ} : ∃ y < x, ∃ u, f y = g u := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := x) (b := (eventually_atTop.1 (hf.hi.eventually (eventually_ge_atTop ((f x).re)))).choose)).exists_bound_of_continuousOn
    hf.cont.continuousOn
  have hsp := (eventually_atTop.1 (hf.hi.eventually (eventually_ge_atTop ((f x).re)))).choose_spec
  set T := (eventually_atTop.1 (hf.hi.eventually (eventually_ge_atTop ((f x).re)))).choose
  obtain ⟨_, ⟨⟨y, rfl⟩, ⟨u, hu⟩⟩, hy⟩ := hZ.1 (min (-b) (f x).re)
  refine ⟨y, ?_, u, hu.symm⟩
  by_contra hxy
  rw [not_lt] at hxy
  rcases le_total y T with h | h
  · have h1 := hb y ⟨hxy, h⟩
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    linarith [min_le_left (-b) (f x).re]
  · have h1 : (f x).re ≤ (f y).re := hsp y h
    linarith [min_le_right (-b) (f x).re]

/-- A contact far to the right lies after each inner time. -/
theorem contact_right (hf : ProperLine f) (hZ : atBothEnds (range f ∩ range g)) {x : ℝ} : ∃ y > x, ∃ u, f y = g u := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_le_atBot ((f x).re)))
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := T) (b := x)).exists_bound_of_continuousOn hf.cont.continuousOn
  obtain ⟨_, ⟨⟨y, rfl⟩, ⟨u, hu⟩⟩, hy⟩ := hZ.2 (max b (f x).re)
  refine ⟨y, ?_, u, hu.symm⟩
  by_contra hxy
  rw [gt_iff_lt, not_lt] at hxy
  rcases le_total T y with h | h
  · have h1 := hb y ⟨h, hxy⟩
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).2
    linarith [le_max_left b (f x).re]
  · have h1 : (f y).re ≤ (f x).re := hT y h
    linarith [le_max_right b (f x).re]

/-- **Two lines which meet far out on both sides have gaps with compact closures.** -/
theorem gap_compact (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (hZ : atBothEnds (range f ∩ range g))
    {z : ℂ} (hz : z ∈ Gap f g) : IsCompact (closure (connectedComponentIn (Gap f g) z)) := by
  obtain ⟨s₀, s₁, t₀, t₁, h, hin, -⟩ := exists_cell hf hg hfg hz
  obtain ⟨m, hm⟩ := exists_between h.slt
  have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨h.s0.trans_lt hm.1, hm.2.trans_le h.s1⟩
  have bad : ∀ y u, f y = g u → ∀ s ∈ Ioo s₀ s₁, lt s ≠ y := fun y u hyu s hs e => by
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt u
    refine h.free s hs t ⟨ht.1.le, ht.2.le⟩ ?_
    rw [lineArc_mid ⟨h.s0.trans_lt hs.1, hs.2.trans_le h.s1⟩, lineArc_mid ht, e, hyu]
  have e0 : 0 < s₀ := by
    refine lt_of_le_of_ne h.s0 fun e => ?_
    obtain ⟨y, hy, u, hyu⟩ := contact_left hf hZ (x := lt m)
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt y
    exact bad _ u hyu s ⟨e ▸ hs.1, ((lt_strictMono.lt_iff_lt hs hmI).1 hy).trans hm.2⟩ rfl
  have e1 : s₁ < 1 := by
    refine lt_of_le_of_ne h.s1 fun e => ?_
    obtain ⟨y, hy, u, hyu⟩ := contact_right hf hZ (x := lt m)
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt y
    exact bad _ u hyu s ⟨hm.1.trans ((lt_strictMono.lt_iff_lt hmI hs).1 hy), e ▸ hs.2⟩ rfl
  have i0 := contact_of ⟨e0, h.slt.trans e1⟩ h.t0I h.opening
  have i1 := contact_of ⟨e0.trans h.slt, e1⟩ h.t1I h.closing
  have hJ := h.jordan hf hg
  have hsub : closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) ⊆ Diam := by
    rw [InteractingSLE.WangWu.closure_jordanIn hJ]
    refine union_subset h.inside_Diam ?_
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact lineArc_mem ⟨e0.trans_le hs.1, hs.2.trans_lt e1⟩
    · exact lineArc_mem ⟨i0.1.1.trans_le hs.1, hs.2.trans_lt i1.1.2⟩
  have hK : IsCompact (closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) :=
    (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
  have hK' := hK.image_of_continuousOn (continuousOn_unpk.mono hsub)
  refine hK'.of_isClosed_subset isClosed_closure (closure_minimal (fun w hw => ?_) hK'.isClosed)
  rw [h.comp_eq hf hg hfg hin] at hw
  exact ⟨pk w, subset_closure hw, unpk_pk w⟩

end IGBlueprint.Lib.N40_4Fin
