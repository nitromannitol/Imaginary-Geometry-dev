import IGBlueprint.Lib.N78_TrlFinLft

/-!
# 78.1, `boundary_steps`, `TimesOnce`: the two paths

`off`: in each interval of time the lift of one path has a point on no sheet of the other lift. `single`: such a point is visited once, also modulo a
full turn. `tail`: both facts on the two curves.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N78_Bon
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.SeedM

variable {f g : ℝ → ℂ}

theorem deck_of_exp' {w w' : ℂ} (h : Complex.exp w = Complex.exp w') : ∃ n : ℤ, w = deck n w' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [hn]; simp only [deck, fullTurn]; push_cast; ring

theorem swap (h : Core f g) : Core g (deck 1 ∘ f) :=
  ⟨h.lg, proper_deck h.lf 1, h.hi, below_trans h.lf h.lg h.lo 1, h.n2, fun s t hst h' => h.n1 s t hst ((sub_trans 1).1 h')⟩

/-- A point of `f` on a sheet of `g` is on one of the two neighbours. -/
theorem near (h : Core f g) {r : ℝ} {k : ℤ} (hr : f r ∈ range (deck k ∘ g)) : f r ∈ range g ∨ f r ∈ range (deck (-1) ∘ g) := by
  obtain ⟨r', hr'⟩ := hr
  have hb : Below g (deck 1 ∘ g) := h.hi.trans (below_trans h.lf h.lg h.lo 1)
  have h2 : Below (deck (-1) ∘ g) f := by
    have := below_trans h.lg (proper_deck h.lf 1) h.hi (-1)
    rwa [deck_comp, show (-1 : ℤ) + 1 = 0 by norm_num, deck_zero_comp] at this
  rcases le_or_gt 0 k with hk | hk
  · have h1 := below_deck h.lg hb hk
    rw [deck_zero_comp] at h1
    exact Or.inl (mem_range_of_notMem h.lg (h.lo.down h.lf r) (hr' ▸ h1.up (proper_deck h.lg k) r'))
  · have h1 := below_deck h.lg hb (by omega : k ≤ -1)
    exact Or.inr (mem_range_of_notMem (proper_deck h.lg _) (hr' ▸ h1.down (proper_deck h.lg k) r') (h2.up h.lf r))

/-- An arc of `f` inside `g` holds an arc of `g`. -/
theorem flip (hf : ProperLine f) (hg : ProperLine g) {s t : ℝ} (hst : s < t) (hs : f '' Icc s t ⊆ range g) :
    ∃ u v, u < v ∧ g '' Icc u v ⊆ range f := by
  let R := Function.invFun g ∘ f
  have hR : ∀ x ∈ Icc s t, g (R x) = f x := fun x hx => Function.invFun_eq (hs (mem_image_of_mem _ hx))
  have hc : ContinuousOn R (Icc s t) := (continuousOn_time hg).comp hf.cont.continuousOn fun x hx => hs (mem_image_of_mem _ hx)
  have hl : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have hr : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hne : R s ≠ R t := fun h => hst.ne (hf.inj (by rw [← hR s hl, ← hR t hr, h]))
  have hi := intermediate_value_uIcc (by rwa [uIcc_of_le hst.le] : ContinuousOn R (uIcc s t))
  rw [uIcc_of_le hst.le] at hi
  refine ⟨min (R s) (R t), max (R s) (R t), min_lt_max.2 hne, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hi hy
  exact ⟨x, (hR x hx).symm⟩

/-- **In each interval of time there is a point on no sheet of the other lift.** -/
theorem off (h : Core f g) {s t : ℝ} (hst : s < t) : ∃ r ∈ Ioo s t, ∀ k : ℤ, f r ∉ range (deck k ∘ g) := by
  by_contra! hn
  have hn' : ∀ r ∈ Ioo s t, f r ∈ range g ∨ f r ∈ range (deck (-1) ∘ g) := fun r hr => by
    obtain ⟨k, hk⟩ := hn r hr; exact near h hk
  have sub (a b : ℝ) (hab : a < b) (F : ℝ → ℂ) (hF : ∀ r ∈ Ioo a b, f r ∈ range F) : ∃ u v, u < v ∧ f '' Icc u v ⊆ range F := by
    obtain ⟨u, h1, h2⟩ := exists_between hab
    obtain ⟨v, h3, h4⟩ := exists_between h2
    refine ⟨u, v, h3, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hF r ⟨h1.trans_le hr.1, hr.2.trans_lt h4⟩
  by_cases ha : ∀ r ∈ Ioo s t, f r ∈ range g
  · obtain ⟨u, v, huv, hu⟩ := sub s t hst g ha
    exact h.n1 u v huv hu
  · push Not at ha
    obtain ⟨r, hr, hrg⟩ := ha
    have ho : IsOpen (f ⁻¹' (range g)ᶜ ∩ Ioo s t) := by
      refine IsOpen.inter (IsOpen.preimage h.lf.cont ?_) isOpen_Ioo
      obtain ⟨c1, c2, -, c4, -⟩ := h.lg.sides
      rw [← c4]; exact c1.union c2
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho r ⟨hrg, hr⟩
    rw [Real.ball_eq_Ioo] at hb
    obtain ⟨u, v, huv, hu⟩ := sub (r - ε) (r + ε) (by linarith) (deck (-1) ∘ g) fun x hx =>
      (hn' x (hb hx).2).resolve_left (hb hx).1
    obtain ⟨u', v', huv', hu'⟩ := flip h.lf (proper_deck h.lg (-1)) huv hu
    refine h.n2 u' v' huv' ?_
    rwa [← sub_trans (-1), deck_comp, show (-1 : ℤ) + 1 = 0 by norm_num, deck_zero_comp]

/-- **Such a point is visited once.** -/
theorem single (h : Core f g) {r r' : ℝ} (hr : ∀ k : ℤ, f r ∉ range (deck k ∘ g)) (he : Complex.exp (f r') = Complex.exp (f r)) : r' = r := by
  have hb : Below f (deck 1 ∘ f) := h.lo.trans h.hi
  have key : ∀ x y : ℝ, ∀ k : ℤ, 0 < k → f x = deck k (f y) → f x ∈ range g := fun x y k hk hxy => by
    have h1 := h.hi.trans (below_deck h.lf hb (by omega : 1 ≤ k))
    refine mem_range_of_notMem h.lg (h.lo.down h.lf x) ?_
    rw [hxy]; exact h1.up (proper_deck h.lf k) y
  obtain ⟨k, hk⟩ := deck_of_exp' he
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · have : f r = deck (-k) (f r') := by rw [hk, deck_add, neg_add_cancel]; simp [deck]
    exact absurd (key r r' (-k) (by omega) this) (by simpa [deck_zero_comp] using hr 0)
  · subst h0; exact h.lf.inj (by rw [hk]; simp [deck])
  · obtain ⟨y, hy⟩ := key r' r k h0 hk
    refine absurd ⟨y, ?_⟩ (hr (-k))
    show deck (-k) (g y) = f r
    rw [hy, hk, deck_add, neg_add_cancel]; simp [deck]

/-! ### On the curves -/

/-- The clock of a curve along its lift. -/
theorem read {a : Passage} {A : Curve} (h : a.lifts A) : ∃ E : unitInterval ≃ₜ unitInterval, StrictMono E ∧ E 0 = 0 ∧ E 1 = 1 ∧
    (∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → A.run (E t) = pt (Complex.exp (a.pos (N29_5Fin.lt t)))) ∧
    A.run (E 0) = pt 0 ∧ A.run (E 1) = pole := by
  obtain ⟨hl, rfl⟩ := h
  obtain ⟨hp, -⟩ := proper_of_line hl
  obtain ⟨E, h1, -, h2, h3, h4⟩ := line_clock hp
  refine ⟨E, h1, h2, h3, fun t ht => by rw [h4, exp_arc ht], ?_, ?_⟩
  · rw [h4]; show expPacked (pt (lineArc _ 0)) = _
    rw [lineArc_zero, N34_3.expPacked_neg_one]
  · rw [h4]; show expPacked (pt (lineArc _ 1)) = _
    rw [lineArc_one, N34_3.expPacked_one]

theorem mids (t : unitInterval) : t = 0 ∨ t = 1 ∨ (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rcases Icc_cases t.2 with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr h)

theorem of_lift {a b : Passage} {A B : Curve} (ha : a.lifts A) (hb : b.lifts B)
    (H : ∀ s t : ℝ, s < t → ∃ r ∈ Ioo s t, (∀ r', Complex.exp (a.pos r') = Complex.exp (a.pos r) → r' = r) ∧
      ∀ r', Complex.exp (b.pos r') ≠ Complex.exp (a.pos r)) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ t ∈ Ioo u v, A.times (A.run t) = {t} ∧ A.run t ∉ B.trace := by
  obtain ⟨E, h1, h2, h3, h4, h5, h6⟩ := read ha
  obtain ⟨F, -, -, -, k4, k5, k6⟩ := read hb
  obtain ⟨u', p1, p2⟩ := exists_between huv
  obtain ⟨v', p3, p4⟩ := exists_between p2
  obtain ⟨x, hx⟩ := E.surjective ⟨u', hu.trans p1.le, by linarith⟩
  obtain ⟨y, hy⟩ := E.surjective ⟨v', by linarith, p4.le.trans hv⟩
  have hxy : x < y := h1.lt_iff_lt.1 (by rw [hx, hy]; exact p3)
  have hx0 : 0 < x := h1.lt_iff_lt.1 (by rw [hx, h2]; exact Subtype.coe_lt_coe.1 (show (0 : ℝ) < u' from lt_of_le_of_lt hu p1))
  have hy1 : y < 1 := h1.lt_iff_lt.1 (by rw [hy, h3]; exact Subtype.coe_lt_coe.1 (show v' < (1 : ℝ) from lt_of_lt_of_le p4 hv))
  have hxm : (x : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hxy.trans hy1⟩
  have hym : (y : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hx0.trans hxy, hy1⟩
  obtain ⟨r, hr, hr1, hr2⟩ := H _ _ (lt_strictMono hxm hym hxy)
  obtain ⟨z, hz, rfl⟩ := N29_5Fin.exists_lt r
  let w : unitInterval := ⟨z, hz.1.le, hz.2.le⟩
  have hxz : x < w := (lt_strictMono.lt_iff_lt hxm hz).1 hr.1
  have hzy : w < y := (lt_strictMono.lt_iff_lt hz hym).1 hr.2
  have e : A.run (E w) = pt (Complex.exp (a.pos (N29_5Fin.lt z))) := h4 w hz
  refine ⟨E w, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := h1 hxz; rw [hx] at this; exact p1.trans this
  · have := h1 hzy; rw [hy] at this; exact lt_trans this p4
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨(E w).2, rfl⟩)
    rintro t ⟨ht, hte⟩
    obtain ⟨t', ht'⟩ := E.surjective ⟨t, ht⟩
    have e' : A.run (E t') = A.run (E w) := by rw [ht']; exact hte
    suffices t' = w by rw [← this, ht']; rfl
    rw [e] at e'
    rcases mids t' with rfl | rfl | hm
    · rw [h5] at e'; exact absurd (OnePoint.coe_injective e').symm (Complex.exp_ne_zero _)
    · rw [h6] at e'; exact absurd e'.symm (OnePoint.coe_ne_infty _)
    · rw [h4 t' hm] at e'
      exact Subtype.ext (lt_strictMono.injOn hm hz (hr1 _ (OnePoint.coe_injective e')))
  · rintro ⟨t, ht, hte⟩
    obtain ⟨t', ht'⟩ := F.surjective ⟨t, ht⟩
    have e' : B.run (F t') = A.run (E w) := by rw [ht']; exact hte
    rw [e] at e'
    rcases mids t' with rfl | rfl | hm
    · rw [k5] at e'; exact absurd (OnePoint.coe_injective e').symm (Complex.exp_ne_zero _)
    · rw [k6] at e'; exact absurd e'.symm (OnePoint.coe_ne_infty _)
    · rw [k4 t' hm] at e'
      exact hr2 _ (OnePoint.coe_injective e')

theorem off_exp {r r' : ℝ} (hr : ∀ k : ℤ, f r ∉ range (deck k ∘ g)) : Complex.exp (g r') ≠ Complex.exp (f r) := fun he => by
  obtain ⟨k, hk⟩ := deck_of_exp' he.symm
  exact hr k ⟨r', hk.symm⟩

/-- **Each path has in each interval of time a point visited once and not on the other path.** -/
theorem tail {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (∃ t ∈ Ioo u v, x.1.times (x.1.run t) = {t} ∧ x.1.run t ∉ x.2.trace) ∧
      ∃ t ∈ Ioo u v, x.2.times (x.2.run t) = {t} ∧ x.2.run t ∉ x.1.trace := by
  have hc := core_of_ordered h
  refine ⟨of_lift h.1 h.2.1 (fun s t hst => ?_) hu huv hv, of_lift h.2.1 h.1 (fun s t hst => ?_) hu huv hv⟩
  · obtain ⟨r, hr, ho⟩ := off hc hst
    exact ⟨r, hr, fun r' he => single hc ho he, fun r' => off_exp ho⟩
  · obtain ⟨r, hr, ho⟩ := off (swap hc) hst
    refine ⟨r, hr, fun r' he => single (swap hc) ho he, fun r' => off_exp fun k hk => ho (k - 1) ?_⟩
    rwa [deck_comp, sub_add_cancel]

end IGBlueprint.Lib.N78_Bon
