import IGBlueprint.Lib.N72_3FinCfgLne

/-!
# Node 72.3, `CfgStep`: the sides of the two lines

* `side_f`, `side_g`: a point of the left half-plane is below the line iff its image is below the wall.
* `bel_fg`, `bel_gf`: the line `Gl` is above `Fl` and below the next sheet of `Fl`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N77_2Fin (deck_cancel proper_deck)

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

/-- The part of the left half-plane below a line which ends in the closed right half-plane and leaves the left one only above the root. -/
theorem half_side {φ : ℝ → ℂ} (hφ : ProperLine φ) {c : ℝ} (h1 : ∀ x ≥ c, 0 ≤ (φ x).re) (h2 : ∀ x < c, (φ x).re ≤ 0 ∧ ((φ x).re = 0 → 0 < (φ x).im))
    (h3 : ∀ z : ℂ, 0 ≤ z.re → z.re < z.im → z ∉ downSet φ) : IsPreconnected (Hl ∩ downSet φ) := by
  have hl : ∀ n : ℤ, deck n (-1) ∈ Hl := fun n => by show (deck n (-1)).re < 0; rw [deck_re]; simp
  obtain ⟨M, hM⟩ := N55_1Fin.high_up hφ (-1)
  refine (side_inner hφ (S := downSet φ) (T := upSet φ) (U := Hl) (P := Hlᶜ) (x₁ := c) (R := 0) (Or.inr ⟨rfl, rfl⟩) (sch_down hφ) open_Hl
    (convex_halfSpace_re_lt 0).isPreconnected (fun G _ h _ z hz => not_not.1 fun h' => Set.disjoint_left.1 h hz h') disjoint_compl_right (fun z hz => hz)
    (fun x hx => not_lt.2 (h1 x hx)) (fun x hx => ?_) ⟨_, hl M, fun h => Set.disjoint_left.1 hφ.sides.2.2.1 (hM M le_rfl) h⟩).2
  obtain ⟨h4, h5⟩ := h2 x hx
  rcases h4.lt_or_eq with h6 | h6
  · exact ⟨Hl, open_Hl, h6, Set.disjoint_left.2 fun z hz h7 => h7 hz.1⟩
  · refine ⟨{z | z.re < z.im}, isOpen_lt Complex.continuous_re Complex.continuous_im, by show (φ x).re < (φ x).im; rw [h6]; exact h5 h6, Set.disjoint_left.2 fun z hz h7 => ?_⟩
    exact h3 z (not_lt.1 h7) hz.1 hz.2

/-- A cone which is above a line. -/
theorem cone_up {φ : ℝ → ℂ} (hφ : ProperLine φ) (h : ∀ x, 0 < (φ x).re → (φ x).im ≤ (φ x).re) {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.re < z.im) : z ∉ downSet φ := by
  have key : ∀ w : ℂ, 0 < w.re → w.re < w.im → w ∈ upSet φ := fun w w1 w2 => hφ.mem_upSet_of_ray fun t ht => by
    rintro ⟨x, e1⟩
    have h3 : (φ x).re = w.re := by rw [e1]; simp
    have h4 : (φ x).im = w.im + t := by rw [e1]; simp
    have := h x (by rw [h3]; exact w1)
    rw [h3, h4] at this; linarith
  rw [← N29_5Fin.mem_closure_upSet hφ, Metric.mem_closure_iff]
  intro ε hε
  set δ := min (ε / 2) ((z.im - z.re) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨z + (δ : ℂ), key _ (by simp; linarith) ?_, ?_⟩
  · have : δ ≤ (z.im - z.re) / 2 := min_le_right _ _
    simp; linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact (min_le_left _ _).trans_lt (by linarith)

/-- **The sides of two lines which correspond under the chart.** -/
theorem Cx.side_eq (h : Cx e a b T d s E Y x₀ y₀ y₁) {c φ : ℝ → ℂ} (hc : ProperLine c) (hφ : ProperLine φ) (h1 : IsPreconnected (E '' Hl ∩ downSet c))
    (h2 : IsPreconnected (Hl ∩ downSet φ)) (h3 : ∀ z ∈ Hl, z ∈ range φ ↔ E z ∈ range c) {z : ℂ} (hz : z ∈ Hl) : z ∈ downSet φ ↔ E z ∈ downSet c := by
  have hm : ∀ {v : ℂ} (n : ℤ), v ∈ Hl → deck n v ∈ Hl := fun {v} n hv => by show (deck n v).re < 0; rw [deck_re]; exact hv
  -- one low point for both
  obtain ⟨N, hN⟩ := N55_1Fin.low_down hφ (-1)
  obtain ⟨N', hN'⟩ := N55_1Fin.low_down hc (E (-1))
  set p := deck (min N N') (-1)
  have hp : p ∈ Hl := hm _ (by show (-1 : ℂ).re < 0; simp)
  have p1 : p ∈ downSet φ := hN _ (min_le_left _ _)
  have p2 : E p ∈ downSet c := by rw [h.per]; exact hN' _ (min_le_right _ _)
  obtain ⟨c1, c2, c3, c4, -⟩ := hc.sides
  obtain ⟨f1, f2, f3, f4, -⟩ := hφ.sides
  constructor
  · intro hz1
    have h4 : IsPreconnected (E '' (Hl ∩ downSet φ)) := h2.image _ (h.cE.mono fun w hw => le_of_lt (show w.re < 0 from hw.1))
    have hne : (E '' (Hl ∩ downSet φ) ∩ downSet c).Nonempty := ⟨E p, ⟨p, ⟨hp, p1⟩, rfl⟩, p2⟩
    refine h4.subset_right_of_subset_union c1 c2 c3 ?_ hne (mem_image_of_mem E ⟨hz, hz1⟩)
    rw [c4]; rintro _ ⟨w, hw, rfl⟩ h5
    exact (N29_5Fin.range_notMem_sides hφ _).2 (((h3 w hw.1).2 h5).choose_spec.symm ▸ hw.2)
  · intro hz1
    have h4 : IsPreconnected (Ei E '' (E '' Hl ∩ downSet c)) := h1.image _ (h.ei_cont.mono inter_subset_left)
    have hne : (Ei E '' (E '' Hl ∩ downSet c) ∩ downSet φ).Nonempty := ⟨p, ⟨E p, ⟨⟨p, hp, rfl⟩, p2⟩, h.ei hp⟩, p1⟩
    have := h4.subset_right_of_subset_union f1 f2 f3 ?_ hne (mem_image_of_mem (Ei E) ⟨mem_image_of_mem E hz, hz1⟩)
    · rwa [h.ei hz] at this
    · rw [f4]; rintro _ ⟨_, ⟨⟨w, hw, rfl⟩, h6⟩, rfl⟩ h5
      rw [h.ei hw] at h5
      exact (N29_5Fin.range_notMem_sides hc _).2 (((h3 w hw).1 h5).choose_spec.symm ▸ h6)

theorem tg_re (r : ℝ) : (tg r).re = r := rfl
theorem tg_im (r : ℝ) : (tg r).im = min r 1 := rfl

/-! ### The points of the lines -/

theorem fl_lt {y : ℝ} (hy : y < y₁) : Fl a b E y₁ q y = Fw b E (a.pos y) := gu_lt hy
theorem fl_ge {y : ℝ} (hy : y₁ ≤ y) : Fl a b E y₁ q y = tl q (y - y₁) := gu_ge hy
theorem gl_lt {x : ℝ} (hx : x < x₀) : Gl b E x₀ x = Fw b E (b.pos x) := gu_lt hx
theorem gl_ge {x : ℝ} (hx : x₀ ≤ x) : Gl b E x₀ x = tg (x - x₀) := gu_ge hx
theorem gl_x₀ : Gl b E x₀ x₀ = 0 := by rw [gl_ge le_rfl, sub_self]; exact Complex.ext rfl (min_eq_left zero_le_one)
theorem fl_y₁ : Fl a b E y₁ q y₁ = ax q := by rw [fl_ge le_rfl, sub_self, tl_axis zero_le_one]; simp
theorem fl_root : Fl a b E y₁ q (y₁ + 1) = 0 := by rw [fl_ge (by linarith), tl_axis (by linarith)]; simp [ax_zero]

namespace Cx

variable (h : Cx e a b T d s E Y x₀ y₀ y₁)
include h

/-- A point of a wall in the domain is new. -/
theorem in_new {z : ℂ} (hz : z ∈ Hl) : (∀ y, E z = a.pos y → y < y₁) ∧ ∀ x, E z = b.pos x → x < x₀ := by
  have key : ∀ u, E z = u → ¬ Old d s u := fun u e1 ⟨t, ht, e2⟩ => h.out z hz 0 t ht (by rw [dz, e2, e1])
  exact ⟨fun y e1 => not_le.1 fun h1 => key _ e1 ((h.old_a y).2 h1), fun x e1 => not_le.1 fun h1 => key _ e1 ((h.old_b' x).2 h1)⟩

theorem fw_E {u z : ℂ} (hu : u ∈ Nw a b y₁ x₀) (hz : z ∈ Hl) (e1 : E z = u) : z = Fw b E u :=
  h.inj z hz _ (h.fw_spec hu).1 (e1.trans (h.fw_spec hu).2.symm)

theorem ran_g {z : ℂ} (hz : z ∈ Hl) : z ∈ range (Gl b E x₀) ↔ E z ∈ range b.pos := by
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_or_ge x x₀ with hx | hx
    · rw [gl_lt hx, (h.fw_spec (h.nwb hx)).2]; exact ⟨x, rfl⟩
    · rw [gl_ge hx] at hz; exact absurd (show x - x₀ < 0 from hz) (by linarith)
  · rintro ⟨x, e1⟩
    have hx := (h.in_new hz).2 x e1.symm
    exact ⟨x, by rw [gl_lt hx, ← h.fw_E (h.nwb hx) hz e1.symm]⟩

theorem gl_right (x : ℝ) (h1 : 0 < (Gl b E x₀ x).re) : x₀ < x ∧ Gl b E x₀ x = tg (x - x₀) := by
  rcases lt_or_ge x x₀ with hx | hx
  · rw [gl_lt hx] at h1; exact absurd h1 (not_lt.2 (h.fw_spec (h.nwb hx)).1)
  · rw [gl_ge hx] at h1 ⊢
    exact ⟨by have : 0 < x - x₀ := h1; linarith, rfl⟩

theorem cone_g {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.re < z.im) : z ∉ downSet (Gl b E x₀) :=
  cone_up h.line_g (fun x hx => by rw [(h.gl_right x hx).2]; exact min_le_left _ _) h1 h2

/-- **The sides of the upper line.** -/
theorem side_g {z : ℂ} (hz : z ∈ Hl) : z ∈ downSet (Gl b E x₀) ↔ E z ∈ downSet b.pos :=
  h.side_eq h.lb h.line_g h.side_b.2 (half_side h.line_g (c := x₀) (fun x hx => by rw [gl_ge hx]; show 0 ≤ x - x₀; linarith)
    (fun x hx => by rw [gl_lt hx]; exact ⟨(h.fw_spec (h.nwb hx)).1, h.fw_axis (h.nwb hx)⟩) fun z h1 h2 => h.cone_g h1 h2) (fun z hz => h.ran_g hz) hz

/-- A new wall point is a limit of points of the domain below the upper wall. -/
theorem fw_mem {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) {S : Set ℂ} (h1 : ∀ z ∈ E '' Hl, z ∈ downSet b.pos → Ei E z ∈ S) : Fw b E u ∈ closure S := by
  have := h.down_ne (h.nw_bd hu)
  refine mem_closure_of_tendsto (h.fw_lim hu) ?_
  filter_upwards [h.nw_U hu, self_mem_nhdsWithin] with z z1 z2 using h1 z z1 z2

theorem fw_down_g {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) : Fw b E u ∈ closure (Hl ∩ downSet (Gl b E x₀)) :=
  h.fw_mem hu fun z z1 z2 => ⟨h.ei_mem z1, (h.side_g (h.ei_mem z1)).2 (by rw [h.ei_eq z1]; exact z2)⟩

end Cx

namespace Cy

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

theorem ran_f {z : ℂ} (hz : z ∈ Hl) : z ∈ range (Fl a b E y₁ q) ↔ E z ∈ range a.pos := by
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_or_ge x y₁ with hx | hx
    · rw [fl_lt hx, (h.fw_spec (h.nwa hx)).2]; exact ⟨x, rfl⟩
    · rw [fl_ge hx] at hz; exact absurd hz (not_lt.2 (tl_re _ _))
  · rintro ⟨x, e1⟩
    have hx := (h.in_new hz).1 x e1.symm
    exact ⟨x, by rw [fl_lt hx, ← h.fw_E (h.nwa hx) hz e1.symm]⟩

theorem fl_right (x : ℝ) (h1 : 0 < (Fl a b E y₁ q x).re) : (Fl a b E y₁ q x).im = 0 := by
  rcases lt_or_ge x y₁ with hx | hx
  · rw [fl_lt hx] at h1; exact absurd h1 (not_lt.2 (h.fw_spec (h.nwa hx)).1)
  · rw [fl_ge hx] at h1 ⊢; exact tl_right h1

theorem cone_f {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.re < z.im) : z ∉ downSet (Fl a b E y₁ q) :=
  cone_up h.line_f (fun x hx => by rw [h.fl_right x hx]; exact hx.le) h1 h2

/-- **The sides of the lower line.** -/
theorem side_f {z : ℂ} (hz : z ∈ Hl) : z ∈ downSet (Fl a b E y₁ q) ↔ E z ∈ downSet a.pos :=
  h.side_eq h.la h.line_f h.side_a.2 (half_side h.line_f (c := y₁) (fun x hx => by rw [fl_ge hx]; exact tl_re _ _)
    (fun x hx => by rw [fl_lt hx]; exact ⟨(h.fw_spec (h.nwa hx)).1, h.fw_axis (h.nwa hx)⟩) fun z h1 h2 => h.cone_f h1 h2) (fun z hz => h.ran_f hz) hz

/-- **The upper line is above the lower line.** -/
theorem bel_fg : Below (Fl a b E y₁ q) (Gl b E x₀) := by
  refine N29_5Fin.below_of_down h.line_f h.line_g ?_
  rintro _ ⟨x, rfl⟩
  rcases lt_or_ge x y₁ with hx | hx
  · rw [fl_lt hx]; exact closure_mono inter_subset_right (h.fw_down_g (h.nwa hx))
  · rw [fl_ge hx]
    set z := tl q (x - y₁)
    by_cases h0 : z.re = 0 ∧ z.im = 0
    · rw [show z = Gl b E x₀ x₀ by rw [gl_x₀]; exact Complex.ext h0.1 h0.2]
      exact (h.line_g.subset_closure_sides ⟨_, rfl⟩).2
    refine subset_closure (h.line_g.mem_downSet_of_ray fun t ht => ?_)
    rintro ⟨x', e1⟩
    have h1 : (Gl b E x₀ x').re = z.re := by rw [e1]; simp
    have h2 : (Gl b E x₀ x').im = z.im - t := by rw [e1]; simp
    have h3 : z.im ≤ 0 := tl_im h.hq.2 _
    rcases (tl_re q (x - y₁)).eq_or_lt with h4 | h4
    · have h5 : z.re = 0 := h4.symm
      rcases lt_or_ge x' x₀ with hx' | hx'
      · rw [gl_lt hx'] at h1 h2
        have := h.fw_axis (h.nwb hx') (h1.trans h5)
        linarith
      · rw [gl_ge hx', tg_re] at h1
        rw [gl_ge hx', tg_im, h1, h5, min_eq_left zero_le_one] at h2
        exact h0 ⟨h5, by linarith⟩
    · obtain ⟨h5, h6⟩ := h.gl_right x' (h1 ▸ h4)
      rw [h6, tg_im] at h2
      have : 0 < min (x' - x₀) 1 := lt_min (by linarith) one_pos
      linarith

/-- **The upper line is below the next sheet of the lower line.** -/
theorem bel_gf : Below (Gl b E x₀) (deck 1 ∘ Fl a b E y₁ q) := by
  have hl1 := proper_deck h.line_f 1
  refine N29_5Fin.below_of_down h.line_g hl1 ?_
  rintro _ ⟨x, rfl⟩
  rcases lt_or_ge x x₀ with hx | hx
  · rw [gl_lt hx]
    refine h.fw_mem (h.nwb hx) fun z z1 z2 => ?_
    have h1 := h.below2.1 z2
    rw [N56_4Fin.mem_dn h.la] at h1
    rw [N56_4Fin.mem_dn h.line_f]
    obtain ⟨h2, h3⟩ := h.deck_U z1 (-1)
    rw [← h3, h.side_f (h.ei_mem h2), h.ei_eq h2]
    exact h1
  · rw [gl_ge hx]
    refine subset_closure (hl1.mem_downSet_of_ray fun t ht => ?_)
    rintro ⟨x', e1⟩
    have h1 : (Fl a b E y₁ q x').re = x - x₀ := by rw [← deck_re 1]; exact (congrArg Complex.re e1).trans (by simp [tg_re])
    have h2 : (Fl a b E y₁ q x').im + fullTurn = min (x - x₀) 1 - t := by
      have := congrArg Complex.im e1
      rw [comp_apply, deck_im] at this
      simpa [tg_im] using this
    have hpi : 1 < fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
    have h4 : min (x - x₀) 1 ≤ 1 := min_le_right _ _
    rcases hx.eq_or_lt with h3 | h3
    · subst h3
      rw [sub_self] at h1 h2
      rw [min_eq_left zero_le_one] at h2
      rcases lt_or_ge x' y₁ with hx' | hx'
      · rw [fl_lt hx'] at h1 h2
        have := h.fw_axis (h.nwa hx') h1
        linarith
      · rw [fl_ge hx'] at h2
        have := tl_low h.hq (r := x' - y₁) (by linarith)
        linarith
    · rw [h.fl_right x' (by rw [h1]; linarith)] at h2
      linarith

end Cy

end IGBlueprint.Lib.N72_3Fin.Cfg
