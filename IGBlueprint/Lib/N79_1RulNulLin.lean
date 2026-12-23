import IGBlueprint.Lib.N79_1RulWalCel

/-!
# `NullStep` (step 1b of 79.1): two ordered lines through the strip

`Line f e M Y`: a proper line, horizontal at height `e` before time 0, in the strip from time 0 to time 1, horizontal at height `Y` after it.
`Two`: two such lines, the first below the second. For a connected set `U` in the strip off the lines, the points of `closure U` in the gap
which lie on one edge of the strip belong to one open interval, whose ends are not in the gap (`Two.ends`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulNul

open IGBlueprint N29_1 N29_5Fin N79_1RulWal

/-- The point at height `y` of the vertical line at `x`. -/
def vp (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I

@[simp] theorem vp_re (x y : ℝ) : (vp x y).re = x := by simp [vp]
@[simp] theorem vp_im (x y : ℝ) : (vp x y).im = y := by simp [vp]
theorem eq_vp {z : ℂ} {x : ℝ} (h : z.re = x) : z = vp x z.im := by apply Complex.ext <;> simp [h]
theorem vp_cont (x : ℝ) : Continuous (vp x) := by unfold vp; fun_prop
theorem vp_inj {x y y' : ℝ} (h : vp x y = vp x y') : y = y' := by simpa using congrArg Complex.im h

structure Line (f : ℝ → ℂ) (e M Y : ℝ) : Prop where
  proper : ProperLine f
  left : ∀ t ≤ 0, f t = (t : ℂ) + (e : ℂ) * Complex.I
  right : ∀ t, 1 ≤ t → f t = ((M + (t - 1) : ℝ) : ℂ) + (Y : ℂ) * Complex.I
  lt : ∀ t < 1, (f t).re < M
  nonneg : ∀ t, 0 ≤ t → 0 ≤ (f t).re

namespace Line
variable {f : ℝ → ℂ} {e M Y : ℝ} (F : Line f e M Y)
include F

theorem neg {t : ℝ} (ht : t < 0) : (f t).re < 0 := by rw [F.left t ht.le]; simpa using ht

theorem time {t : ℝ} (h : 0 ≤ (f t).re) : 0 ≤ t := by by_contra h1; linarith [F.neg (not_le.1 h1)]

theorem edge {t : ℝ} (h : (f t).re = M) : t = 1 := by
  rcases lt_or_ge t 1 with h1 | h1
  · exact absurd h (F.lt t h1).ne
  · rw [F.right t h1] at h; simp at h; linarith

theorem late {t : ℝ} (h : (f t).re ≤ M) : t ≤ 1 := by
  by_contra h1
  rw [F.right t (not_le.1 h1).le] at h; simp at h; linarith [not_le.1 h1]

theorem one : f 1 = vp M Y := by rw [F.right 1 le_rfl]; simp [vp]

/-- The line from a contact with the left edge on, with a horizontal beginning. -/
theorem tail {s y : ℝ} (h : f s = vp 0 y) : ∃ T : ℝ → ℂ, ProperLine T ∧ (∀ t ≤ 0, T t = (t : ℂ) + (y : ℂ) * Complex.I) ∧
    (∀ t, 0 ≤ t → 0 ≤ (T t).re) ∧ ∀ t, T t ∈ range f ∨ (T t).re < 0 := by
  have hs : 0 ≤ s := F.time (by rw [h]; simp)
  let T : ℝ → ℂ := fun t => if t ≤ 0 then (t : ℂ) + (y : ℂ) * Complex.I else f (s + t)
  have h1 : ∀ t ≤ 0, T t = (t : ℂ) + (y : ℂ) * Complex.I := fun t ht => ite_eq_left ht
  have h2 : ∀ t, 0 ≤ t → T t = f (s + t) := fun t ht => by
    rcases ht.eq_or_lt with h3 | h3
    · rw [← h3, h1 0 le_rfl, add_zero, h]; simp [vp]
    · exact ite_eq_right (not_le.2 h3)
  have h3 : ∀ t, 0 ≤ t → 0 ≤ (T t).re := fun t ht => by rw [h2 t ht]; exact F.nonneg _ (by linarith)
  have h4 : ∀ t < 0, (T t).re < 0 := fun t ht => by rw [h1 t ht.le]; simpa using ht
  refine ⟨T, ⟨?_, ?_, ?_, ?_⟩, h1, h3, fun t => ?_⟩
  · refine Continuous.if_le (by fun_prop) (F.proper.cont.comp (by fun_prop)) continuous_id continuous_const ?_
    rintro t rfl
    rw [add_zero, h]; simp [vp]
  · intro a b he
    rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
    · rw [h1 a ha.le, h1 b hb.le] at he; simpa using he
    · have := h4 a ha; rw [he] at this; linarith [h3 b hb]
    · have := h4 b hb; rw [← he] at this; linarith [h3 a ha]
    · rw [h2 a ha, h2 b hb] at he; linarith [F.proper.inj he]
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [Function.comp_apply, h1 t ht]; simp
  · refine (F.proper.hi.comp (tendsto_atTop_add_const_left _ s tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    show (f (s + t)).re = (T t).re
    rw [h2 t ht]
  · rcases lt_or_ge t 0 with ht | ht
    · exact Or.inr (h4 t ht)
    · exact Or.inl ⟨_, (h2 t ht).symm⟩

/-- **No contact between two free points of the left edge** near a connected set. -/
theorem sep {U : Set ℂ} (hU : IsPreconnected U) (hpos : ∀ z ∈ U, 0 < z.re) (hoff : ∀ z ∈ U, z ∉ range f) {y₁ y y₂ : ℝ} (h1 : y₁ < y)
    (h2 : y < y₂) (c1 : vp 0 y₁ ∈ closure U) (c2 : vp 0 y₂ ∈ closure U) (o1 : vp 0 y₁ ∉ range f) (o2 : vp 0 y₂ ∉ range f) :
    vp 0 y ∉ range f := by
  rintro ⟨s, hs⟩
  obtain ⟨T, hT, hl, hp, hr⟩ := F.tail hs
  have off : ∀ z : ℂ, 0 ≤ z.re → z ∉ range f → z ∉ range T := by
    rintro z hz hz' ⟨t, rfl⟩
    rcases hr t with h | h
    · exact hz' h
    · linarith
  have a1 : vp 0 y₁ ∈ downSet T := left_down hT hl hp (by simp) (by simpa using h1) (off _ (by simp) o1)
  have a2 : vp 0 y₂ ∈ upSet T := left_up hT hl hp (by simp) (by simpa using h2) (off _ (by simp) o2)
  obtain ⟨hU1, hD1, hdis, -⟩ := hT.sides
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.1 c1 _ (hD1.mem_nhds a1)
  obtain ⟨w, hw, hwU⟩ := mem_closure_iff_nhds.1 c2 _ (hU1.mem_nhds a2)
  have := stay_down hT hU (fun x hx => off x (hpos x hx).le (hoff x hx)) hzU hz hwU
  exact Set.disjoint_left.1 hdis hw this

end Line

/-- A line on the vertical line at `x` which avoids the range stays on one side. -/
theorem gap_of_seg {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {x y₁ y₂ : ℝ} (h : y₁ < y₂) (h1 : vp x y₁ ∈ Gap f g)
    (hoff : ∀ y ∈ Ioo y₁ y₂, vp x y ∉ range f ∧ vp x y ∉ range g) : ∀ y ∈ Ioo y₁ y₂, vp x y ∈ Gap f g := by
  have hS : IsPreconnected (vp x '' Ico y₁ y₂) := isPreconnected_Ico.image _ (vp_cont x).continuousOn
  have hm : vp x y₁ ∈ vp x '' Ico y₁ y₂ := ⟨y₁, ⟨le_rfl, h⟩, rfl⟩
  have of : ∀ z ∈ vp x '' Ico y₁ y₂, z ∉ range f ∧ z ∉ range g := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hy.1.eq_or_lt with h3 | h3
    · rw [← h3]
      exact ⟨fun ⟨t, ht⟩ => (range_notMem_sides hf t).1 (ht ▸ h1.1), fun ⟨t, ht⟩ => (range_notMem_sides hg t).2 (ht ▸ h1.2)⟩
    · exact hoff y ⟨h3, hy.2⟩
  intro y hy
  have hy' : vp x y ∈ vp x '' Ico y₁ y₂ := ⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩
  exact ⟨stay_up hf hS (fun z hz => (of z hz).1) hm h1.1 hy', stay_down hg hS (fun z hz => (of z hz).2) hm h1.2 hy'⟩

structure Two (f g : ℝ → ℂ) (e e' M Y Y' : ℝ) : Prop where
  F : Line f e M Y
  G : Line g e' M Y'
  b : Below f g
  wide : 0 < M

/-- A connected set in the strip between the lines, off them. -/
structure Cell (f g : ℝ → ℂ) (M : ℝ) (U : Set ℂ) : Prop where
  conn : IsPreconnected U
  gap : U ⊆ Gap f g
  strip : ∀ z ∈ U, z.re ∈ Ioo 0 M

namespace Two
variable {f g : ℝ → ℂ} {e e' M Y Y' : ℝ} (X : Two f g e e' M Y Y')
include X

theorem isOpen_gap : IsOpen (Gap f g) := X.F.proper.sides.1.inter X.G.proper.sides.2.1

theorem gap_off {z : ℂ} (hz : z ∈ Gap f g) : z ∉ range f ∧ z ∉ range g :=
  ⟨fun ⟨t, ht⟩ => (range_notMem_sides X.F.proper t).1 (ht ▸ hz.1), fun ⟨t, ht⟩ => (range_notMem_sides X.G.proper t).2 (ht ▸ hz.2)⟩

/-- The free points of an edge near `U` form an interval. -/
theorem conv {U : Set ℂ} (C : Cell f g M U) {x : ℝ} (hx : x = 0 ∨ x = M) {y₁ y₂ : ℝ} (c1 : vp x y₁ ∈ closure U) (c2 : vp x y₂ ∈ closure U)
    (o1 : vp x y₁ ∈ Gap f g) (o2 : vp x y₂ ∈ Gap f g) : ∀ y ∈ Ioo y₁ y₂, vp x y ∈ Gap f g := by
  intro y hy
  have hlt : y₁ < y₂ := hy.1.trans hy.2
  refine gap_of_seg X.F.proper X.G.proper hlt o1 (fun y hy => ?_) y hy
  rcases hx with rfl | rfl
  · have pos := fun z hz => (C.strip z hz).1
    exact ⟨X.F.sep C.conn pos (fun z hz => (X.gap_off (C.gap hz)).1) hy.1 hy.2 c1 c2 (X.gap_off o1).1 (X.gap_off o2).1,
      X.G.sep C.conn pos (fun z hz => (X.gap_off (C.gap hz)).2) hy.1 hy.2 c1 c2 (X.gap_off o1).2 (X.gap_off o2).2⟩
  · constructor
    · rintro ⟨t, ht⟩
      have h1 := X.F.edge (t := t) (by rw [ht]; simp)
      have h2 : y = Y := vp_inj (x := x) (by rw [← ht, h1, X.F.one])
      refine Set.disjoint_left.1 X.F.proper.sides.2.2.1 o1.1 (ray_down X.F.proper fun u hu => ?_)
      rw [X.F.edge (t := u) (by rw [hu]; simp), X.F.one, vp_im, vp_im, ← h2]; exact hy.1
    · rintro ⟨t, ht⟩
      have h1 := X.G.edge (t := t) (by rw [ht]; simp)
      have h2 : y = Y' := vp_inj (x := x) (by rw [← ht, h1, X.G.one])
      refine Set.disjoint_left.1 X.G.proper.sides.2.2.1 (ray_up X.G.proper fun u hu => ?_) o2.2
      rw [X.G.edge (t := u) (by rw [hu]; simp), X.G.one, vp_im, vp_im, ← h2]; exact hy.2

/-- The interval of the gap on a vertical line around a point. -/
theorem seg {x y₀ : ℝ} (h : vp x y₀ ∈ Gap f g) : ∃ c c' : ℝ, c < y₀ ∧ y₀ < c' ∧ vp x c ∉ Gap f g ∧ vp x c' ∉ Gap f g ∧
    ∀ y ∈ Ioo c c', vp x y ∈ Gap f g := by
  obtain ⟨H, hH⟩ := X.G.proper.exists_im_bound x x
  obtain ⟨H', hH'⟩ := X.F.proper.exists_im_bound x x
  have hcl : IsClosed {y : ℝ | vp x y ∉ Gap f g} := (X.isOpen_gap.preimage (vp_cont x)).isClosed_compl
  set S := {y : ℝ | vp x y ∉ Gap f g} ∩ Ici y₀ with hS
  set S' := {y : ℝ | vp x y ∉ Gap f g} ∩ Iic y₀ with hS'
  have n1 : S.Nonempty := by
    refine ⟨max y₀ (H + 1), fun h1 => Set.disjoint_left.1 X.G.proper.sides.2.2.1 (ray_up X.G.proper fun t ht => ?_) h1.2, mem_Ici.2 (le_max_left _ _)⟩
    have := hH t (by rw [ht]; simp)
    rw [vp_im]; linarith [le_abs_self (g t).im, le_max_right y₀ (H + 1)]
  have n2 : S'.Nonempty := by
    refine ⟨min y₀ (-H' - 1), fun h1 => Set.disjoint_left.1 X.F.proper.sides.2.2.1 h1.1 (ray_down X.F.proper fun t ht => ?_), mem_Iic.2 (min_le_left _ _)⟩
    have := hH' t (by rw [ht]; simp)
    rw [vp_im]; linarith [neg_abs_le (f t).im, min_le_right y₀ (-H' - 1)]
  have b1 : BddBelow S := ⟨y₀, fun y hy => hy.2⟩
  have b2 : BddAbove S' := ⟨y₀, fun y hy => hy.2⟩
  have m1 := (hcl.inter isClosed_Ici).csInf_mem n1 b1
  have m2 := (hcl.inter isClosed_Iic).csSup_mem n2 b2
  refine ⟨sSup S', sInf S, lt_of_le_of_ne m2.2 fun he => m2.1 (by rw [he]; exact h), lt_of_le_of_ne m1.2 fun he => m1.1 (by rw [← he]; exact h),
    m2.1, m1.1, fun y hy => ?_⟩
  by_contra hn
  rcases le_total y y₀ with h1 | h1
  · linarith [hy.1, le_csSup b2 (show y ∈ S' from ⟨hn, h1⟩)]
  · linarith [hy.2, csInf_le b1 (show y ∈ S from ⟨hn, h1⟩)]

/-- **The free points of an edge near `U`** lie in one interval of the gap. -/
theorem ends {U : Set ℂ} (C : Cell f g M U) {x : ℝ} (hx : x = 0 ∨ x = M) (hne : ∃ y₀, vp x y₀ ∈ closure U ∧ vp x y₀ ∈ Gap f g) :
    ∃ c c' : ℝ, c < c' ∧ vp x c ∉ Gap f g ∧ vp x c' ∉ Gap f g ∧ (∀ y ∈ Ioo c c', vp x y ∈ Gap f g) ∧
      ∀ y, vp x y ∈ closure U → vp x y ∈ Gap f g → y ∈ Ioo c c' := by
  obtain ⟨y₀, h1, h2⟩ := hne
  obtain ⟨c, c', a1, a2, a3, a4, a5⟩ := X.seg h2
  refine ⟨c, c', a1.trans a2, a3, a4, a5, fun y h3 h4 => ⟨?_, ?_⟩⟩
  · by_contra h
    rcases (not_lt.1 h).eq_or_lt with h5 | h5
    · exact a3 (h5 ▸ h4)
    · exact a3 (X.conv C hx h3 h1 h4 h2 c ⟨h5, a1⟩)
  · by_contra h
    rcases (not_lt.1 h).eq_or_lt with h5 | h5
    · exact a4 (h5 ▸ h4)
    · exact a4 (X.conv C hx h1 h3 h2 h4 c' ⟨a2, h5⟩)

end Two

end IGBlueprint.Lib.N79_1RulNul
