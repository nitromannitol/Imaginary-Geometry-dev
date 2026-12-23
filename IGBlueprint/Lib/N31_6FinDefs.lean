import IGBlueprint.Lib.N29_11FinLog
import IGBlueprint.Lib.N31_6

/-!
# Node 31.6: the winding of two opposite-angle joins, definitions and steps

Everything is read in the log plane about the third seed `v`, with ray `e`. `Hub`: what is used of
this ray. `Strip`, `Gap`: the closed and the open strip between two consecutive lifts of it.
`Arm`: a ray from another seed whose lifts stay on one closed side of every lift of `e`.
The steps are `StripLift`, `GapOnce`, `Follow`, `TailIndex`, `TailShift`, `FreeTail`.
`attach_unique` and `walk_winds` derive the two clauses of 31.6 from them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N31_6Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.WindSwap (WindsP)

/-- The deck translation by `n` turns. -/
def turn (n : ℤ) : ℂ := fullTurn * n * Complex.I

def Gap (e : PlaneRay) (c : ℤ) : Set ℂ := upSet (line e c) ∩ downSet (line e (c + 1))

def Strip (e : PlaneRay) (c : ℤ) : Set ℂ :=
  closure (upSet (line e c)) ∩ closure (downSet (line e (c + 1)))

/-- What is used of the ray `e` from the seed `v`. -/
structure Hub (e : PlaneRay) (v : ℂ) : Prop where
  nice : Nice e
  mono : ∀ m, downSet (line e m) ⊆ downSet (line e (m + 1))
  self : ∀ s t, pos e v s = pos e v t → CR (pos e v) (pos e v) s t

/-- A ray `x` from `u` which stays on one closed side of every lift of `e`. -/
structure Arm (e : PlaneRay) (v : ℂ) (x : ℝ → ℂ) (u : ℂ) : Prop where
  ridge : Ridge x u
  miss : ∀ t, x t ≠ v
  ne : u ≠ v
  off : ∀ t, pos e v t ≠ u
  side : ∀ b, Continuous b → prj v b = x → ∀ i,
    range b ⊆ closure (upSet (line e i)) ∨ range b ⊆ closure (downSet (line e i))

/-- No arc of `x` runs along `e`. -/
def NoRun (e : PlaneRay) (v : ℂ) (x : ℝ → ℂ) : Prop :=
  ∀ b, Continuous b → prj v b = x → ∀ i p q, p < q → ¬ b '' Icc p q ⊆ range (line e i)

/-- A lift of a directed curve about `v`, up to its end at infinity. -/
structure Lft (C : Curve) (v : ℂ) (l : ℝ → ℂ) : Prop where
  cont : ContinuousOn l (Ico 0 1)
  val : ∀ s ∈ Ico (0 : ℝ) 1, pt (Complex.exp (l s) + v) = C.run s

/-- A lift which starts in the open strip and stays in the closed one. -/
structure Good (e : PlaneRay) (v : ℂ) (c : ℤ) (C : Curve) (l : ℝ → ℂ) : Prop where
  lift : Lft C v l
  gap : l 0 ∈ Gap e c
  strip : ∀ s ∈ Ico (0 : ℝ) 1, l s ∈ Strip e c

/-- From some time on the lift is the lift of index `m` of `e`, in its positive direction. -/
def Tailed (l : ℝ → ℂ) (e : PlaneRay) (m : ℤ) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (t : ℝ) (τ : ℝ → ℝ),
    StrictMonoOn τ (Ico s 1) ∧ BijOn τ (Ico s 1) (Ici t) ∧ ∀ r ∈ Ico s 1, l r = line e m (τ r)

/-- After the times `s` and `t` the two lifts are translates by `n` turns. -/
def Shift (l l' : ℝ → ℂ) (s t : ℝ) (n : ℤ) : Prop :=
  ∃ E : Ico s 1 ≃o Ico t 1, ∀ r : Ico s 1, l r = l' (E r) + turn n

def Attached (e : PlaneRay) (v : ℂ) (c : ℤ) (C : Curve) (i : Fin 2) : Prop :=
  ∃ l, Good e v c C l ∧ Tailed l e (c + (i.val : ℤ))

/-! ### The steps -/

/-- An arm has a lift in every strip. -/
def StripLift : Prop := ∀ e v x u, Hub e v → Arm e v x u → ∀ c, ∃ l, Good e v c (crv x u) l

/-- A point of the open strip has no other translate in the closed one. -/
def GapOnce : Prop := ∀ e v, Hub e v → ∀ (c : ℤ) (p : ℂ) (n : ℤ),
  p ∈ Gap e c → p + turn n ∈ Strip e c → n = 0

/-- An arm which merges with `e` follows one of the two walls. -/
def Follow : Prop := ∀ e v x u c l, Hub e v → Ridge x u → Good e v c (crv x u) l →
  (∃ s t, Mat x (pos e v) s t) → ∃ i : Fin 2, Tailed l e (c + (i.val : ℤ))

/-- Lifts which follow walls and are translates by `n` turns: the indices differ by `n`. -/
def TailIndex : Prop := ∀ e v, Hub e v → ∀ (l l' : ℝ → ℂ) (m m' n : ℤ) (s t : ℝ),
  s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
    Tailed l e m → Tailed l' e m' → Shift l l' s t n → m = m' + n

/-- On a common tail two lifts are translates. -/
def TailShift : Prop := ∀ v x u y w l l' s t (hx : Ridge x u) (hy : Ridge y w),
  Lft (crv x u) v l → Lft (crv y w) v l' → Mat x y s t → ∃ n, Shift l l' (ck hx s) (ck hy t) n

/-- Arms which never run along `e` have no displacement at their merger. -/
def FreeTail : Prop := ∀ e v c x u y w l l' s t n, Hub e v → Ridge x u → NoRun e v x →
  Good e v c (crv x u) l → Good e v c (crv y w) l' → s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
    Shift l l' s t n → n = 0

/-! ### Assembly -/

variable {e : PlaneRay} {v : ℂ} {c : ℤ}

theorem turn_zero : turn 0 = 0 := by simp [turn]

theorem exp_turn (p : ℂ) (n : ℤ) : Complex.exp (p + turn n) = Complex.exp p := by
  have h : turn n = n * (2 * π * Complex.I) := by unfold turn fullTurn; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exists_turn {p q : ℂ} (h : Complex.exp p = Complex.exp q) : ∃ n, p = q + turn n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by rw [hn]; unfold turn fullTurn; push_cast; ring⟩

/-- Two lifts of one curve differ by one deck translation. -/
theorem lifts_differ {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ r, Complex.exp (f r) = Complex.exp (g r))
    (r₀ : X) : ∃ n, ∀ r, f r = g r + turn n := by
  obtain ⟨n, hn⟩ := exists_turn (h r₀)
  exact ⟨n, congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hf (hg.add continuous_const)
    (funext fun r => Subtype.ext (by
      show Complex.exp (f r) = Complex.exp (g r + turn n)
      rw [exp_turn, h])) r₀ hn)⟩

theorem Lft.exp_eq {C : Curve} {l l' : ℝ → ℂ} (h : Lft C v l) (h' : Lft C v l') {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : Complex.exp (l s) = Complex.exp (l' s) :=
  add_right_cancel (OnePoint.coe_injective ((h.val s hs).trans (h'.val s hs).symm))

/-- The start in the open strip is unique. -/
theorem start_unique (h1 : GapOnce) (H : Hub e v) {C D : Curve} {l l' : ℝ → ℂ}
    (h : Good e v c C l) (h' : Good e v c D l') (h0 : C.start = D.start) : l 0 = l' 0 := by
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h2 : Complex.exp (l' 0) = Complex.exp (l 0) := add_right_cancel (b := v)
    (OnePoint.coe_injective ((h'.lift.val 0 hz).trans (h0.symm.trans (h.lift.val 0 hz).symm)))
  obtain ⟨n, hn⟩ := exists_turn h2
  have h3 := h1 e v H c (l 0) n h.gap (hn ▸ h'.strip 0 hz)
  rw [hn, h3, turn_zero, add_zero]

/-- The lift in a strip is unique. -/
theorem good_unique (h1 : GapOnce) (H : Hub e v) {C : Curve} {l l' : ℝ → ℂ}
    (h : Good e v c C l) (h' : Good e v c C l') : ∀ s ∈ Ico (0 : ℝ) 1, l s = l' s := by
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hc : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  obtain ⟨n, hn⟩ := lifts_differ (continuousOn_iff_continuous_domRestrict.1 h.lift.cont)
    (continuousOn_iff_continuous_domRestrict.1 h'.lift.cont)
    (fun r => h.lift.exp_eq h'.lift r.2) ⟨0, hz⟩
  have h2 : l 0 = l' 0 + turn n := hn ⟨0, hz⟩
  have h3 : turn n = 0 := by
    rw [start_unique h1 H h h' rfl] at h2
    exact add_eq_left.1 h2.symm
  intro s hs
  have h4 : l s = l' s + turn n := hn ⟨s, hs⟩
  rw [h4, h3, add_zero]

/-- **The first clause.** -/
theorem attach_unique (h1 : GapOnce) (h2 : StripLift) (h3 : Follow) (h4 : TailIndex)
    (H : Hub e v) {x : ℝ → ℂ} {u : ℂ} (hx : Arm e v x u) (hm : ∃ s t, Mat x (pos e v) s t) :
    ∃! i : Fin 2, Attached e v c (crv x u) i := by
  obtain ⟨l, hl⟩ := h2 e v x u H hx c
  obtain ⟨i, hi⟩ := h3 e v x u c l H hx.ridge hl hm
  refine ⟨i, ⟨l, hl, hi⟩, fun j ⟨l', hl', hj⟩ => ?_⟩
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h5 := h4 e v H l' l _ _ 0 0 0 hz hz hj hi ⟨OrderIso.refl _, fun r => by
    rw [turn_zero, add_zero]; exact good_unique h1 H hl' hl r r.2⟩
  exact Fin.ext (by omega)

theorem liftTo {C : Curve} {l : ℝ → ℂ} (h : Lft C v l) {t : ℝ} (ht : t < 1) :
    N31_6.LiftTo C v (fun s => (l s).im) t := by
  have hs : ∀ s ∈ Icc 0 t, s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt ht⟩
  refine ⟨fun s h1 => ?_, Complex.continuous_im.comp_continuousOn (h.cont.mono hs), fun s h1 => ?_⟩
  · rw [← h.val s (hs s h1)]; exact OnePoint.coe_ne_infty _
  · rw [← h.val s (hs s h1)]
    show ArgOf _ (Complex.exp (l s) + v - v)
    rw [add_sub_cancel_right]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp

/-- **The second clause**: the winding of the walk around `v`. -/
theorem walk_winds (h1 : GapOnce) (h2 : StripLift) (h4 : TailIndex) (h5 : TailShift)
    (h6 : FreeTail) (H : Hub e v) {x x' y y' : ℝ → ℂ} {u u' : ℂ} (huu : u ≠ u')
    (hx : Arm e v x u) (hx' : Arm e v x' u') (hy : Arm e v y u) (hy' : Arm e v y' u')
    (hn : NoRun e v y')
    (hL : IsLeast ((crv x u).tailPairs (crv x' u')) ((crv x u).merger (crv x' u')))
    (hR : IsLeast ((crv y' u').tailPairs (crv y u)) ((crv y' u').merger (crv y u)))
    {i j : Fin 2} (hi : Attached e v c (crv x u) i) (hj : Attached e v c (crv x' u') j) :
    WindsP (((crv x u).joinPath (crv x' u')).join ((crv y' u').joinPath (crv y u))) v
      ((i.val : ℤ) - (j.val : ℤ)) := by
  obtain ⟨l, hl, hi⟩ := hi
  obtain ⟨l', hl', hj⟩ := hj
  obtain ⟨r, hr⟩ := h2 e v y u H hy c
  obtain ⟨r', hr'⟩ := h2 e v y' u' H hy' c
  obtain ⟨s, t, hst, hm⟩ := (mem_tailPairs hx.ridge hx'.ridge).1 hL.1
  obtain ⟨p, q, hpq, hm'⟩ := (mem_tailPairs hy'.ridge hy.ridge).1 hR.1
  obtain ⟨n, hsh⟩ := h5 v x u x' u' l l' s t hx.ridge hx'.ridge hl.lift hl'.lift hst
  obtain ⟨n', hsh'⟩ := h5 v y' u' y u r' r p q hy'.ridge hy.ridge hr'.lift hr.lift hpq
  have cs := ck_mem hx.ridge s
  have ct := ck_mem hx'.ridge t
  have cp := ck_mem hy'.ridge p
  have cq := ck_mem hy.ridge q
  have e1 := h4 e v H l l' _ _ n _ _ ⟨cs.1.le, cs.2⟩ ⟨ct.1.le, ct.2⟩ hi hj hsh
  have e2 : n' = 0 := h6 e v c y' u' y u r' r _ _ n' H hy'.ridge hn hr' hr cp cq hsh'
  -- the displacement at a merger
  have disp : ∀ {a b : ℝ → ℂ} {s t : ℝ} {n : ℤ}, s < 1 → t < 1 → Shift a b s t n →
      a s = b t + turn n := by
    rintro a b s t n hs ht ⟨E, hE⟩
    have h7 : ((E ⟨s, le_rfl, hs⟩ : Ico t 1) : ℝ) = t := by
      refine le_antisymm ?_ (E ⟨s, le_rfl, hs⟩).2.1
      have h8 : E ⟨s, le_rfl, hs⟩ ≤ E (E.symm ⟨t, le_rfl, ht⟩) :=
        E.monotone (E.symm ⟨t, le_rfl, ht⟩).2.1
      rw [E.apply_symm_apply] at h8
      exact h8
    have h9 := hE ⟨s, le_rfl, hs⟩
    rwa [h7] at h9
  have d1 := disp cs.2 ct.2 hsh
  have d2 := disp cp.2 cq.2 hsh'
  have sx := run_zero hx.ridge
  have sx' := run_zero hx'.ridge
  have sy := run_zero hy.ridge
  have sy' := run_zero hy'.ridge
  have hne : pt u ≠ pt u' := fun h => huu (OnePoint.coe_injective h)
  have hL1 : (crv x u).start ≠ (crv x' u').start := by
    show (crv x u).run 0 ≠ (crv x' u').run 0
    rw [sx, sx']; exact hne
  have hR1 : (crv y' u').start ≠ (crv y u).start := by
    show (crv y' u').run 0 ≠ (crv y u).run 0
    rw [sy, sy']; exact hne.symm
  refine N31_6.winds_walk (α := fun s => (l s).im) (β := fun s => (l' s).im)
    (γ := fun s => (r s).im) (δ := fun s => (r' s).im) hL1 hR1 hL hR (sx.trans sy.symm)
    (sx'.trans sy'.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hm]; exact liftTo hl.lift cs.2
  · rw [hm]; exact liftTo hl'.lift ct.2
  · rw [hm']; exact liftTo hr.lift cq.2
  · rw [hm']; exact liftTo hr'.lift cp.2
  · exact congrArg Complex.im (start_unique h1 H hl hr (sx.trans sy.symm))
  · exact congrArg Complex.im (start_unique h1 H hl' hr' (sx'.trans sy'.symm))
  · rw [hm, hm']
    show (l (ck hx.ridge s)).im - (l' (ck hx'.ridge t)).im +
      ((r' (ck hy'.ridge p)).im - (r (ck hy.ridge q)).im) = _
    rw [d1, d2, e2, turn_zero, add_zero, sub_self, add_zero, Complex.add_im, add_sub_cancel_left]
    have e3 : n = (i.val : ℤ) - (j.val : ℤ) := by omega
    rw [← e3]
    unfold turn
    simp [mul_comm]

end IGBlueprint.Lib.N31_6Fin
