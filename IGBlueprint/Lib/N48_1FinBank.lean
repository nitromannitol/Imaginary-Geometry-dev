import IGBlueprint.Lib.N48_1FinSmall
import IGBlueprint.Lib.N29_15FinGeo

/-!
# Node 48.1: the lens at a given time of the first ray

`lens_right`, `lens_left`: a point of the first line which is not on its next sheet is on the right wall of a based and
scaled lens, and its translate is on the left wall of one. `touch_of`, `of_touch`: the crossing of a lens is at the real
point `x` if and only if the second line is at the point with the coordinate `x`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_7Fin
open InteractingSLE.WangWu (jordanIn jordanOut)

section Cells
variable {f g : ℝ → ℂ}

theorem con_zero : (0 : ℝ) ∈ Con f g := ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [lineArc_zero, lineArc_zero]⟩
theorem con_one : (1 : ℝ) ∈ Con f g := ⟨⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [lineArc_one, lineArc_one]⟩

/-- A cell around a time of the upper line off the lower line. -/
theorem cell_up (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {s : ℝ} (hsI : s ∈ Ioo (0 : ℝ) 1) (hs : s ∉ Con g f) :
    ∃ s₀ s₁ t₀ t₁, Cell f g s₀ s₁ t₀ t₁ ∧ s ∈ Ioo t₀ t₁ := by
  have hK := con_closed hg hf
  obtain ⟨t₀, h0, hm0⟩ := (hK.inter_right (isClosed_Iic (a := s))).exists_isGreatest ⟨0, con_zero, hsI.1.le⟩
  obtain ⟨t₁, h1, hm1⟩ := (hK.inter_right (isClosed_Ici (a := s))).exists_isLeast ⟨1, con_one, hsI.2.le⟩
  have a0 : t₀ < s := lt_of_le_of_ne h0.2 fun h => hs (h ▸ h0.1)
  have a1 : s < t₁ := lt_of_le_of_ne h1.2 fun h => hs (h ▸ h1.1)
  obtain ⟨s₀, hs0, e0⟩ := h0.1.2
  obtain ⟨s₁, hs1, e1⟩ := h1.1.2
  refine ⟨s₀, s₁, t₀, t₁, ⟨hs0.1, (contact_lt_iff hf hg hfg hs0 h0.1.1 hs1 h1.1.1 e0 e1).2 (a0.trans a1), hs1.2, h0.1.1.1,
    a0.trans a1, h1.1.1.2, e0, e1, ?_⟩, a0, a1⟩
  intro r hr t ht he
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hs0.1.trans hr.1.le, hr.2.le.trans hs1.2⟩
  have b0 := (contact_lt_iff hf hg hfg hs0 h0.1.1 hrI ht e0 he).1 hr.1
  have b1 := (contact_lt_iff hf hg hfg hrI ht hs1 h1.1.1 he e1).1 hr.2
  have hc : t ∈ Con g f := ⟨ht, r, hrI, he⟩
  rcases le_total t s with h | h
  · exact absurd (hm0 ⟨hc, h⟩) (not_le.2 b0)
  · exact absurd (hm1 ⟨hc, h⟩) (not_le.2 b1)

end Cells

variable {p : Seed} {θ φ : ℝ} {a b : PlaneRay} {l : Lens}

/-- The lens over a given cell. -/
theorem lens_over (hP : Pair p θ φ a b) {s₀ s₁ t₀ t₁ : ℝ} (C : Cell a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ LiftOK l ∧
      bank l.chart .right = pt '' (lineArc a.tipLog '' Ioo s₀ s₁) ∧
      bank l.chart .left = pt '' (lineArc (deck 1 ∘ a.tipLog) '' Ioo t₀ t₁) := by
  have hf := hP.old.line
  have hg : ProperLine (deck 1 ∘ a.tipLog) := N29_7Fin.properLine_deck hP.old
  have hfg : Below a.tipLog (deck 1 ∘ a.tipLog) := hP.below.1.trans hP.below.2
  have hJ := C.jordan hf hg
  obtain ⟨w, hw⟩ : (jordanIn (loop a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁)).Nonempty := by
    obtain ⟨h, -, h2⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
    rw [← h2]; exact ⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩
  obtain ⟨z, hz, rfl⟩ := C.inside_gap hf hg hfg hw
  obtain ⟨l, h1, h2, h3⟩ := N29_9Fin.exists_lens_at hP hz
  have hL := (exists_cellmap hP.old p θ h1.1).1
  have a2 := sheet_zero hP.old p θ
  have c2 := (sheet_line hP.old p θ 1).2.1
  have fa : ProperLine (sheets p θ a.sequence 0).pos := a2 ▸ hf
  have fc : ProperLine (sheets p θ a.sequence 1).pos := c2 ▸ hg
  have hdom : points l.dom = pk ⁻¹' jordanIn (loop a.tipLog (deck 1 ∘ a.tipLog) s₀ s₁ t₀ t₁) := by
    obtain ⟨y, hy, hU⟩ := h1.1.2.1
    rw [gap_sheets hP.old p θ] at hy hU
    rw [hU] at h3 ⊢
    rw [connectedComponentIn_eq h3]
    exact C.comp_eq hf hg hfg hw
  have hb := banks_of (s₀ := s₀) (s₁ := s₁) (t₀ := t₀) (t₁ := t₁) fa fc (by rw [a2, c2]; exact hfg) h1.1.1 h1.1.2.2
    (by rw [a2, c2]; exact C) (by rw [a2, c2]; exact hdom)
  rw [a2, c2] at hb
  exact ⟨l, h1, h2, hL, hb.1, hb.2⟩

theorem lift_of_chart {x : ℝ} {w : ℂ} (h : l.chart (realPt x) = pt (pk w)) : l.liftMap x = w := by
  show unpack (l.chart (pt (x : ℂ))) = w
  rw [show l.chart (pt (x : ℂ)) = _ from h, unpack_pk]

theorem lens_right (hP : Pair p θ φ a b) {s : ℝ} (hs : a.tipLog s ∉ range (deck 1 ∘ a.tipLog)) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ ∃ x : ℝ, 0 < x ∧ l.liftMap x = a.tipLog s := by
  have hf := hP.old.line
  have hg : ProperLine (deck 1 ∘ a.tipLog) := N29_7Fin.properLine_deck hP.old
  have hfg : Below a.tipLog (deck 1 ∘ a.tipLog) := hP.below.1.trans hP.below.2
  obtain ⟨s₀, s₁, t₀, t₁, C, -, h1, h2, -⟩ := cell_at hf hg hfg con_zero con_one (il_mem s).1 (il_mem s).2 fun h => by
    obtain ⟨y, -, -, h3⟩ := con_lt (il_mem s) h
    rw [lt_il] at h3; exact hs ⟨_, h3⟩
  obtain ⟨l, h3, h4, -, h5, -⟩ := lens_over hP C
  have h6 : pt (pk (a.tipLog s)) ∈ bank l.chart .right := by
    rw [h5]; exact ⟨_, ⟨il s, ⟨h1, h2⟩, rfl⟩, by rw [lineArc_mid (il_mem s), lt_il]⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := h6
  exact ⟨l, h3, h4, x, mem_ray.1.1 hx, lift_of_chart he⟩

theorem lens_left (hP : Pair p θ φ a b) {s : ℝ} (hs : deck 1 (a.tipLog s) ∉ range a.tipLog) :
    ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled ∧ ∃ x : ℝ, x < 0 ∧ l.liftMap x = deck 1 (a.tipLog s) := by
  have hf := hP.old.line
  have hg : ProperLine (deck 1 ∘ a.tipLog) := N29_7Fin.properLine_deck hP.old
  have hfg : Below a.tipLog (deck 1 ∘ a.tipLog) := hP.below.1.trans hP.below.2
  obtain ⟨s₀, s₁, t₀, t₁, C, h1⟩ := cell_up hf hg hfg (il_mem s) fun h => by
    obtain ⟨y, -, -, h3⟩ := con_lt (il_mem s) h
    rw [lt_il] at h3; exact hs ⟨_, h3⟩
  obtain ⟨l, h3, h4, -, -, h5⟩ := lens_over hP C
  have h6 : pt (pk (deck 1 (a.tipLog s))) ∈ bank l.chart .left := by
    rw [h5]; exact ⟨_, ⟨il s, h1, rfl⟩, by rw [lineArc_mid (il_mem s), lt_il]; rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := h6
  exact ⟨l, h3, h4, x, mem_ray.2.1 hx, lift_of_chart he⟩

theorem real_mem {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH x, by simpa using hx⟩

/-- The second line at the coordinate `x` gives a point of the crossing. -/
theorem of_touch (hP : Pair p θ φ a b) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {x u : ℝ} (hx : x ≠ 0) (h : b.tipLog u = l.liftMap x) : realPt x ∈ (l.transit p φ b.sequence).trace := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  have hu : u ∈ timesIn l b := ⟨x, real_mem hx, h.symm⟩
  obtain ⟨v, hv, he⟩ := T.ex_time hu
  have h1 := T.pos_eq hv
  obtain ⟨h2, h3⟩ := Trip.pos_spec hu
  rw [he] at h1
  have h4 : posIn l b u = (x : ℂ) := T.ok.inj h2 (real_mem hx) (h3.trans h)
  refine ⟨v, Ioo_subset_Icc_self hv, ?_⟩
  have h5 : (l.traversal (sheets p φ b.sequence 0).packedLine).run v ≠ pole := fun h6 => by
    refine h2.2 ?_
    rw [h1, Function.comp_apply, h6]; rfl
  show (l.traversal (sheets p φ b.sequence 0).packedLine).run v = pt (x : ℂ)
  rw [← h4, h1, Function.comp_apply, N4_5.pt_value' h5]

/-- A point of the crossing on the real axis is a point of the second line. -/
theorem touch_of (hP : Pair p θ φ a b) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {x : ℝ} (hx : x ≠ 0) (h : realPt x ∈ (l.transit p φ b.sequence).trace) : ∃ u, b.tipLog u = l.liftMap x := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨t, ht, he⟩ := h
  have hpar : ContinuousOn (value ∘ (l.traversal (sheets p φ b.sequence 0).packedLine).run) (Ico 0 1) := T.trav.path
  have h0 : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h1 => ?_⟩
    · have h2 := T.trav.start
      rw [h0, Function.comp_apply, show (l.traversal (sheets p φ b.sequence 0).packedLine).run t = realPt x from he] at h2
      exact hx (by exact_mod_cast (show (x : ℂ) = 0 from h2))
    · have h2 := T.trav.far
      have h3 : Continuous (l.traversal (sheets p φ b.sequence 0).packedLine).run := N17_2Window.continuous_run _
      have h4 : (l.traversal (sheets p φ b.sequence 0).packedLine).run 1 = realPt x := by rw [← h1]; exact he
      have h5 : ContinuousAt (value ∘ (l.traversal (sheets p φ b.sequence 0).packedLine).run) 1 :=
        ContinuousAt.comp (N4_5.continuousAt_value (by rw [h4]; exact OnePoint.coe_ne_infty _)) h3.continuousAt
      exact not_tendsto_nhds_of_tendsto_atTop h2 _ (h5.norm.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨lt (χ t), ?_⟩
  have h1 := T.trav.lift t h0
  rw [Function.comp_apply, show (l.traversal (sheets p φ b.sequence 0).packedLine).run t = realPt x from he, T.pos] at h1
  exact h1.symm

end IGBlueprint.Lib.N48_1Fin
