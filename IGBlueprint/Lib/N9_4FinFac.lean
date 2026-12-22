import IGBlueprint.Lib.N7_2FinProf
import IGBlueprint.Lib.N7_3FinWall

/-!
# Node 9.4: the density of a profile with changed ends

`mend`: change some of the ends of a wall. `wf_mend`: the factor of the changed wall is the factor of the
wall, times the powers `eW` of the side derivatives at the new marks, times a correction `eB` which
involves the ratios of the new marks to the other marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint

/-- A mark with its increment and the increment of the absolute displacement. -/
abbrev Dt := ℝ × ℝ × ℝ

/-- The power of a mark. -/
def pw (k : ℝ) (c : Curve) (m : Dt) : ℝ := sideD c m.1 ^ (hExponent k m.2.1 - hExponent k m.2.2)

/-- The factor of a pair. -/
def pr (k : ℝ) (c : Curve) (m m' : Dt) : ℝ :=
  (1 - sideRatio c m.1 m'.1) ^ ((m.2.1 * m'.2.1 - m.2.2 * m'.2.2) / (2 * k))

/-- The factor of a list of marks. -/
def LF (k : ℝ) (c : Curve) : List Dt → ℝ
  | [] => 1
  | m :: l => pw k c m * (l.map (pr k c m)).prod * LF k c l

theorem LF_append (k : ℝ) (c : Curve) (l : List Dt) (m : Dt) :
    LF k c (l ++ [m]) = LF k c l * (l.map fun m' => pr k c m' m).prod * pw k c m := by
  induction l with
  | nil => simp [LF]
  | cons a l ih =>
    simp only [List.cons_append, LF, ih, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    ring

/-- The marks of a wall. -/
def dat (s : Side) (u : Wall) : List Dt :=
  u.steps.map fun m => (s.sign * m.1, m.2, |u.val m.1| - |u.prior m.1|)

/-- The factor of a wall. -/
def wf (k : ℝ) (s : Side) (u : Wall) (c : Curve) : ℝ :=
  (∏ i, sideD c (s.sign * u.pos i) ^ (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))) *
    ∏ i, ∏ j, if i < j then (1 - sideRatio c (s.sign * u.pos i) (s.sign * u.pos j)) ^
        ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k)) else 1

theorem factor_wf {p : Profile} (h : p.one = none) (k : ℝ) (s : Side) (c : Curve) :
    p.factor k s c = wf k s (p.wall s) c := by
  unfold Profile.factor wf
  rw [ite_eq_left (show p.required s from Or.inl h)]

theorem LF_fin (k : ℝ) (c : Curve) (l : List Dt) : LF k c l = (∏ i : Fin l.length, pw k c (l.get i)) *
    ∏ i : Fin l.length, ∏ j : Fin l.length, if i < j then pr k c (l.get i) (l.get j) else 1 := by
  induction l with
  | nil => simp [LF]
  | cons m l ih =>
    have h1 : (l.map (pr k c m)).prod = ∏ j : Fin l.length, pr k c m (l.get j) := by
      rw [← List.prod_ofFn]
      congr 1
      exact (List.ofFn_getElem_eq_map l (pr k c m)).symm
    rw [LF, ih, h1]
    simp only [List.length_cons, Fin.prod_univ_succ, List.get_cons_zero, List.get_cons_succ',
      Fin.succ_lt_succ_iff, ite_false, Fin.succ_pos, ite_true, one_mul,
      Fin.not_lt_zero]
    simp
    ring

theorem wf_eq (k : ℝ) (s : Side) (u : Wall) (c : Curve) : wf k s u c = LF k c (dat s u) := by
  rw [LF_fin]
  have hl : (dat s u).length = u.steps.length := by simp [dat]
  have hg : ∀ i : Fin u.steps.length, (dat s u).get (Fin.cast hl.symm i) =
      (s.sign * u.pos i, u.diff i, u.protectedDiff i) := fun i => by
    simp [dat, Wall.pos, Wall.diff, Wall.protectedDiff]
    exact ⟨Or.inl rfl, rfl, rfl⟩
  have e : ∀ f : Fin (dat s u).length → ℝ, ∏ i, f i = ∏ i : Fin u.steps.length, f (Fin.cast hl.symm i) :=
    fun f => (Fintype.prod_equiv (finCongr hl.symm) _ _ fun i => rfl).symm
  unfold wf
  rw [e, e]
  simp only [hg, e, Fin.cast_lt_cast]
  rfl

/-! ### Changing the ends -/

/-- Change the bottom if `fb`, and the top if `ft`. -/
def mend (fb ft : Bool) (a b : ℝ) (u : Wall) : Wall :=
  let v := if fb then u.changeBottom a else u
  if ft then v.changeTop b else v

theorem val_eq (u : Wall) (r : ℝ) :
    u.val r = u.bottom + (u.steps.map fun m => if m.1 ≤ r then m.2 else 0).sum := N7_3Fin.val_eq u r

theorem prior_eq (u : Wall) (r : ℝ) :
    u.prior r = u.bottom + (u.steps.map fun m => if m.1 < r then m.2 else 0).sum := by
  unfold Wall.prior Wall.pos Wall.diff
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map u.steps fun m : ℝ × ℝ => if m.1 < r then m.2 else 0

theorem top_eq (u : Wall) : u.top = u.bottom + (u.steps.map Prod.snd).sum := by
  unfold Wall.top Wall.diff
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map u.steps Prod.snd

theorem changeBottom_top (u : Wall) (a : ℝ) : (u.changeBottom a).top = u.top := by
  rw [top_eq, top_eq]; simp [Wall.changeBottom]; ring

theorem dat_changeBottom {u : Wall} {a : ℝ} (ha : ∀ m ∈ u.steps, a < m.1) (s : Side) :
    dat s (u.changeBottom a) = (s.sign * a, 2 * u.bottom, 0) :: dat s u := by
  have h0 : (u.steps.map fun m => if m.1 ≤ a then m.2 else 0).sum = 0 := by
    rw [List.map_congr_left (g := fun _ => (0 : ℝ)) fun m hm => ite_eq_right (not_le.2 (ha m hm))]; simp
  have h1 : (u.steps.map fun m => if m.1 < a then m.2 else 0).sum = 0 := by
    rw [List.map_congr_left (g := fun _ => (0 : ℝ)) fun m hm => ite_eq_right (not_lt.2 (ha m hm).le)]; simp
  unfold dat
  have hs : (u.changeBottom a).steps = (a, 2 * u.bottom) :: u.steps := rfl
  have hb : (u.changeBottom a).bottom = -u.bottom := rfl
  rw [hs, List.map_cons]
  refine List.cons_eq_cons.2 ⟨?_, List.map_congr_left fun m hm => ?_⟩
  · simp only [val_eq, prior_eq, hs, hb, List.map_cons, List.sum_cons, le_refl, lt_irrefl, ite_true,
      ite_false, h0, h1, Prod.mk.injEq, true_and]
    rw [show -u.bottom + (2 * u.bottom + 0) = u.bottom by ring, show -u.bottom + (0 + 0) = -u.bottom by ring,
      abs_neg, sub_self]
  · simp only [val_eq, prior_eq, hs, hb, List.map_cons, List.sum_cons, ite_eq_left (ha m hm).le,
      ite_eq_left (ha m hm)]
    ring_nf

theorem dat_changeTop {u : Wall} {b : ℝ} (hb : ∀ m ∈ u.steps, m.1 < b) (s : Side) :
    dat s (u.changeTop b) = dat s u ++ [(s.sign * b, -2 * u.top, 0)] := by
  have h0 : (u.steps.map fun m => if m.1 ≤ b then m.2 else 0).sum = (u.steps.map Prod.snd).sum := by
    rw [List.map_congr_left (g := Prod.snd) fun m hm => ite_eq_left (hb m hm).le]
  have h1 : (u.steps.map fun m => if m.1 < b then m.2 else 0).sum = (u.steps.map Prod.snd).sum := by
    rw [List.map_congr_left (g := Prod.snd) fun m hm => ite_eq_left (hb m hm)]
  unfold dat
  have hs : (u.changeTop b).steps = u.steps ++ [(b, -2 * u.top)] := rfl
  have hb' : (u.changeTop b).bottom = u.bottom := rfl
  rw [hs, List.map_append]
  congr 1
  · refine List.map_congr_left fun m hm => ?_
    simp only [val_eq, prior_eq, hs, hb', List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ite_eq_right (not_le.2 (hb m hm)), ite_eq_right (not_lt.2 (hb m hm).le),
      add_zero]
  · simp only [List.map_cons, List.map_nil, val_eq, prior_eq, hs, hb', List.map_append, List.sum_append,
      List.sum_cons, List.sum_nil, le_refl, lt_irrefl, ite_true, ite_false, h0, h1, add_zero]
    rw [← add_assoc, ← top_eq, show u.top + -2 * u.top = -u.top by ring, abs_neg, sub_self]

/-- The powers of the side derivatives at the new marks. -/
def eW (k : ℝ) (fb ft : Bool) (a b : ℝ) (s : Side) (u : Wall) (c : Curve) : ℝ :=
  (if fb then sideD c (s.sign * a) ^ hExponent k (2 * u.bottom) else 1) *
    if ft then sideD c (s.sign * b) ^ hExponent k (-2 * u.top) else 1

/-- The correction from the ratios of the new marks. -/
def eB (k : ℝ) (fb ft : Bool) (a b : ℝ) (s : Side) (u : Wall) (c : Curve) : ℝ :=
  (if fb then ((dat s u).map (pr k c (s.sign * a, 2 * u.bottom, 0))).prod else 1) *
    if ft then ((if fb then (s.sign * a, 2 * u.bottom, 0) :: dat s u else dat s u).map
      fun m => pr k c m (s.sign * b, -2 * u.top, 0)).prod else 1

theorem pw_new (k : ℝ) (c : Curve) (x d : ℝ) : pw k c (x, d, 0) = sideD c x ^ hExponent k d := by
  unfold pw; simp [hExponent]

/-- **The factor of a wall with changed ends.** -/
theorem wf_mend (k : ℝ) (s : Side) {u : Wall} {a b : ℝ} (hab : a < b) (ha : ∀ m ∈ u.steps, a < m.1)
    (hb : ∀ m ∈ u.steps, m.1 < b) (fb ft : Bool) (c : Curve) :
    wf k s (mend fb ft a b u) c = wf k s u c * eW k fb ft a b s u c * eB k fb ft a b s u c := by
  have hb' : ∀ m ∈ (u.changeBottom a).steps, m.1 < b := fun m hm => by
    rcases List.mem_cons.1 hm with rfl | h
    · exact hab
    · exact hb m h
  cases fb <;> cases ft <;> simp only [mend, eW, eB, ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one]
  · rw [wf_eq, wf_eq, dat_changeTop hb, LF_append, pw_new]; ring
  · rw [wf_eq, wf_eq, dat_changeBottom ha, LF, pw_new]; ring
  · rw [wf_eq, wf_eq, dat_changeTop hb', dat_changeBottom ha, LF_append, LF, pw_new, pw_new,
      changeBottom_top]; ring

theorem repair_eq (u : Wall) (a b : ℝ) :
    u.repair a b = mend (decide (u.bottom < 0)) (decide (u.top < 0)) a b u := by
  unfold Wall.repair mend
  simp

end IGBlueprint.Lib.N9_4Fin
