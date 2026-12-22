import IGBlueprint.Lib.N29_9FinDet

/-!
# Node 29.15: two rays meet if and only if the crossing of a lens touches the real axis

`touch_meet`: if the crossing of a lens of the first ray by the second ray touches the real axis off the origin, then the
two rays meet. `meet_touch`: if the first ray is injective, then the walls of a lens are the whole sheets, so that every
common point of the two rays is seen in every lens. `exists_lens`: there is a based and scaled lens.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_15Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo

variable {p : Seed} {θ φ : ℝ} {a b : PlaneRay} {l : Lens}

/-- There is a based and scaled lens. -/
theorem exists_lens (hP : Pair p θ φ a b) : ∃ l : Lens, l.based p θ a.sequence ∧ l.scaled := by
  obtain ⟨r, -, hr⟩ := N29_9Fin.dense_gap hP zero_lt_one
  obtain ⟨l, h1, h2, -⟩ := N29_9Fin.exists_lens_at hP hr
  exact ⟨l, h1, h2⟩

/-- **A point of the crossing on the real axis is a common point of the two rays.** -/
theorem touch_meet (hP : Pair p θ φ a b) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {x t : ℝ} (hx : x ≠ 0) (ht : t ∈ Ioo (0 : ℝ) 1) (h : (l.transit p φ b.sequence).run t = realPt x) :
    ∃ s u, b.η u = a.η s := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  obtain ⟨-, τ, σ, C⟩ := exists_cellmap hP.old p θ hl
  have h1 := T.trav.lift t ht
  have h2 : (value ∘ (l.traversal (sheets p φ b.sequence 0).packedLine).run) t = (x : ℂ) := by
    rw [Function.comp_apply, show (l.traversal (sheets p φ b.sequence 0).packedLine).run t = realPt x from h]; rfl
  rw [h2, T.pos] at h1
  rcases lt_or_gt_of_ne hx with h3 | h3
  · refine ⟨σ x, lt (χ t), ?_⟩
    rw [← hP.new.exp, ← h1, C.wall.left x h3, Function.comp_apply, exp_deck', hP.old.exp]
  · refine ⟨τ x, lt (χ t), ?_⟩
    rw [← hP.new.exp, ← h1, C.wall.right x h3, hP.old.exp]

/-- A point of the second line over a point of the first ray is on the first line or on its next sheet. -/
theorem on_walls (hP : Pair p θ φ a b) {s u : ℝ} (h : b.η u = a.η s) :
    b.tipLog u ∈ range a.tipLog ∨ b.tipLog u ∈ range (deck 1 ∘ a.tipLog) := by
  have hf := hP.old.line
  have hb : Below a.tipLog (deck 1 ∘ a.tipLog) := hP.below.1.trans hP.below.2
  rw [← hP.new.exp, ← hP.old.exp] at h
  obtain ⟨k, hk⟩ := N29_5Fin.exp_eq_deck h
  have h1 := hP.below.1.up hP.new.line u
  have h2 := hP.below.2.down hP.new.line u
  rcases le_or_gt k 0 with h0 | h0
  · left
    have h3 := (below_deck hf hb h0).down (N29_2.properLine_deck hf k) s
    rw [deck_zero_fun, Function.comp_apply, ← hk] at h3
    exact mem_range_of_notMem hf h3 h1
  · right
    have h3 := (below_deck hf hb (show (1 : ℤ) ≤ k by omega)).up (N29_2.properLine_deck hf k) s
    rw [Function.comp_apply, ← hk] at h3
    exact mem_range_of_notMem (N29_2.properLine_deck hf 1) h2 h3

/-- **All times of the second ray are in every lens**, if the first ray is injective. -/
theorem all_times (hP : Pair p θ φ a b) (ha : Function.Injective a.η)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (u : ℝ) : u ∈ timesIn l b := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  have a2 := sheet_zero hP.old p θ
  have c2 := (sheet_line hP.old p θ 1).2.1
  have hA : ProperLine (sheets p θ a.sequence 0).pos := a2 ▸ hP.old.line
  have hC : ProperLine (sheets p θ a.sequence 1).pos := c2 ▸ N29_2.properLine_deck hP.old.line 1
  -- an end of a lens is not in the plane
  have key : ∀ {q : Sph}, q ∈ (sheets p θ a.sequence 0).packedLine.trace → q ∈ (sheets p θ a.sequence 1).packedLine.trace →
      ∀ r ∈ Ioo (0 : ℝ) 1, q ≠ pt (lineArc (sheets p φ b.sequence 0).pos r) := by
    intro q h1 h2 r hr hq
    obtain ⟨s, hs, h3⟩ := packed_point hA h1
    obtain ⟨s', hs', h4⟩ := packed_point hC h2
    have hD := lineArc_mem (f := (sheets p φ b.sequence 0).pos) hr
    have e1 : lineArc (sheets p θ a.sequence 0).pos s = lineArc (sheets p φ b.sequence 0).pos r :=
      OnePoint.coe_injective (h3.symm.trans hq)
    have e2 : lineArc (sheets p θ a.sequence 1).pos s' = lineArc (sheets p φ b.sequence 0).pos r :=
      OnePoint.coe_injective (h4.symm.trans hq)
    have hsI := mem_Ioo_of_Diam hs (e1 ▸ hD)
    have hsI' := mem_Ioo_of_Diam hs' (e2 ▸ hD)
    have e3 := e1.trans e2.symm
    rw [lineArc_mid hsI, lineArc_mid hsI', a2, c2] at e3
    have e4 := pk_injective e3
    have e5 := congrArg cexp e4
    rw [Function.comp_apply, exp_deck', hP.old.exp, hP.old.exp] at e5
    rw [ha e5, Function.comp_apply] at e4
    refine deck_ne (show (0 : ℤ) ≠ 1 by norm_num) (a.tipLog (lt s')) ?_
    rw [← e4]
    exact congrFun (deck_zero_fun a.tipLog) (lt s')
  obtain ⟨hw1, hw2, -, -⟩ := hl.2.2
  have ht : t₀ < t₁ := by
    have := T.chi_mem (u := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact this.1.trans this.2
  have h0 : t₀ = 0 := by
    by_contra h
    exact key hw1.1 hw2.1 t₀ ⟨lt_of_le_of_ne T.t0 (Ne.symm h), ht.trans_le T.t1⟩ T.en
  have h1 : t₁ = 1 := by
    by_contra h
    exact key hw1.2.1 hw2.2.1 t₁ ⟨T.t0.trans_lt ht, lt_of_le_of_ne T.t1 h⟩ T.ex
  rw [T.mem_iff, h0, h1]
  exact il_mem u

/-- **A common point of the two rays is seen in every lens**, if the first ray is injective. -/
theorem meet_touch (hP : Pair p θ φ a b) (ha : Function.Injective a.η)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) {s u : ℝ} (h : b.η u = a.η s) :
    ∃ x : ℝ, x ≠ 0 ∧ x ∈ (l.transit p φ b.sequence).realTrace := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  have hu := all_times hP ha hl u
  obtain ⟨v, hv, he⟩ := T.chi_surj (T.mem_iff.1 hu)
  have h1 := T.pos_eq hv
  rw [he, lt_il] at h1
  obtain ⟨hz, hzl⟩ := Trip.pos_spec hu
  set z := posIn l b u with hzd
  -- the point is not in the open lens
  have hzH : z ∉ H := fun hH => by
    obtain ⟨x, hx, hU⟩ := hl.2.1
    have h2 := (lift_open hl.1 hH).1
    rw [hU] at h2
    have h3 := connectedComponentIn_subset _ _ h2
    rw [gap_sheets hP.old p θ, hzl] at h3
    rcases on_walls hP h with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [← hr] at h3; exact (range_notMem_sides hP.old.line r).1 h3.1
    · rw [← hr] at h3; exact (range_notMem_sides (N29_2.properLine_deck hP.old.line 1) r).2 h3.2
  have him : z.im = 0 := le_antisymm (not_lt.1 hzH) (mem_clH.1 hz.1)
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  refine ⟨z.re, fun h0 => hz.2 (by rw [mem_singleton_iff, hzr, h0]; rfl), ?_⟩
  refine ⟨v, Ioo_subset_Icc_self hv, ?_⟩
  have h2 : (l.traversal (sheets p φ b.sequence 0).packedLine).run v ≠ pole := fun h3 => by
    refine hz.2 ?_
    rw [h1, Function.comp_apply, h3]; rfl
  show (l.traversal (sheets p φ b.sequence 0).packedLine).run v = pt (z.re : ℂ)
  rw [← hzr, h1, Function.comp_apply, N4_5.pt_value' h2]

end IGBlueprint.Lib.N29_15Fin
