import IGBlueprint.Lib.N8_2FarCum
import IGBlueprint.Lib.N6_3Fix

/-!
# 8.2: the final totals are constant along a pass

IG (proof of `lem:inwardshieldlimit`): "each original upward launch has final totals `-2-w, t`". A
total is the cumulative weight at infinity, and it is read off the boundary heights far out on its
side. Re-rooting translates the heights (`N8_2Heights.atNewRoot_heights`), and restarting keeps the
weights (`N6_3.total_reword`). So every word along a pass has the totals of the pass word.

* `cum_eq_total`: beyond all marks of a side its cumulative is its total.
* `total_atNewRoot`: re-rooting an ordered word keeps both totals.
* `total_step`, `total_cursor`: every cursor word of a pass has the totals of the first word (when
  the words met at connectors are ordered).
* `cum_left_zero_of_last`: at the last connector (no left site on the open ray) the left weight at
  the root is the left total. This feeds `N8_2FarCum.protected_far_last`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Totals
open IGBlueprint IGBlueprint.Lib InteractingSLE N8_2Up

theorem cum_eq_total {w : Word} {s : Side} {r : ℝ} (hr : ∀ p ∈ w.atSide s, |p.1| ≤ r) :
    w.cum s r = w.total s := by
  simp only [Word.cum, Word.total]
  exact Finset.sum_congr rfl fun i _ => if_pos (hr _ (List.get_mem _ _))

theorem total_eq' (w : Word) (s : Side) : w.total s = ((w.atSide s).map Prod.snd).sum := by
  unfold Word.total
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) Prod.snd

/-- The positions of a side are marks. -/
theorem mem_marks_of_mem {w : Word} {s : Side} {p : ℝ × ℝ} (hp : p ∈ w.atSide s) :
    p.1 ∈ w.marks := by
  cases s
  · rw [atSide_left'] at hp
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact N8_2Heights.mem_marks_left w i
  · rw [atSide_right'] at hp
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)

/-- Equal totals from the heights at one far point. -/
theorem total_eq_of_far {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (y : ℝ) (s : Side)
    {x : ℝ} (hx0 : x ≠ 0) (hxs : x ∈ s.ray) (hxys : x + y ∈ s.ray)
    (hxv : x ∉ (w.atNewRoot k y).marks) (hxyw : x + y ∉ w.marks)
    (hcv : (w.atNewRoot k y).cum s |x| = (w.atNewRoot k y).total s)
    (hcw : w.cum s |x + y| = w.total s) :
    (w.atNewRoot k y).total s = w.total s := by
  have hvo : (w.atNewRoot k y).ordered := N8_2FarCum.ordered_newRoot w k y
  have e := N8_2Heights.atNewRoot_heights hk w x y hx0 hxyw
  rw [N8_2Heights.heights_side hvo k hxs hxv, N8_2Heights.heights_side hw k hxys hxyw, hcv,
    hcw] at e
  have hs : s.sign ≠ 0 := by
    cases s <;> norm_num [Side.sign]
  have hsl : s.sign * lam k ≠ 0 := mul_ne_zero hs (N8_2FarCum.lam_ne_zero hk)
  have h := mul_left_cancel₀ hsl e
  linarith

/-- **Re-rooting keeps the totals.** -/
theorem total_atNewRoot {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (y : ℝ) (s : Side) :
    (w.atNewRoot k y).total s = w.total s := by
  have hS : (w.marks ∪ (w.atNewRoot k y).marks).Finite :=
    (N7_1H.finite_marks w).union (N7_1H.finite_marks _)
  obtain ⟨M, hM⟩ := (hS.image fun z : ℝ => |z|).bddAbove
  have hb : ∀ z ∈ w.marks ∪ (w.atNewRoot k y).marks, |z| ≤ M := fun z hz => hM ⟨z, hz, rfl⟩
  have hM0 : 0 ≤ M := by
    have h0 := hb 0 (Or.inl (mem_insert _ _))
    rwa [abs_zero] at h0
  have hy := le_abs_self y
  have hy' := neg_abs_le y
  set X := M + |y| + 1 with hX
  have hXpos : 0 < X := by
    have := abs_nonneg y
    linarith
  cases s
  · -- the far point `-X` on the left
    have hxy : -X + y < 0 := by linarith
    refine total_eq_of_far hk hw y .left (x := -X) (neg_ne_zero.2 hXpos.ne') ?_ ?_ ?_ ?_ ?_ ?_
    · show 0 < Side.sign .left * (-X)
      simp only [Side.sign]
      linarith
    · show 0 < Side.sign .left * (-X + y)
      simp only [Side.sign]
      linarith
    · intro h
      have h1 := hb _ (Or.inr h)
      rw [abs_neg, abs_of_pos hXpos] at h1
      linarith
    · intro h
      have h1 := hb _ (Or.inl h)
      rw [abs_of_neg hxy] at h1
      linarith
    · refine cum_eq_total fun p hp => ?_
      have h1 := hb _ (Or.inr (mem_marks_of_mem hp))
      rw [abs_neg, abs_of_pos hXpos]
      linarith
    · refine cum_eq_total fun p hp => ?_
      have h1 := hb _ (Or.inl (mem_marks_of_mem hp))
      rw [abs_of_neg hxy]
      linarith
  · -- the far point `X` on the right
    have hxy : 0 < X + y := by linarith
    refine total_eq_of_far hk hw y .right (x := X) hXpos.ne' ?_ ?_ ?_ ?_ ?_ ?_
    · show 0 < Side.sign .right * X
      simp only [Side.sign, one_mul]
      exact hXpos
    · show 0 < Side.sign .right * (X + y)
      simp only [Side.sign, one_mul]
      exact hxy
    · intro h
      have h1 := hb _ (Or.inr h)
      rw [abs_of_pos hXpos] at h1
      linarith
    · intro h
      have h1 := hb _ (Or.inl h)
      rw [abs_of_pos hxy] at h1
      linarith
    · refine cum_eq_total fun p hp => ?_
      have h1 := hb _ (Or.inr (mem_marks_of_mem hp))
      rw [abs_of_pos hXpos]
      linarith
    · refine cum_eq_total fun p hp => ?_
      have h1 := hb _ (Or.inl (mem_marks_of_mem hp))
      rw [abs_of_pos hxy]
      linarith

/-- **One walk step keeps the totals** (an ordered word at a connector). -/
theorem total_step (C : Cursor) {k : ℝ} (hk : 0 < k) (s : Side) (hw : C.w.ordered) (t : Side) :
    (C.step k s).w.total t = C.w.total t := by
  unfold Cursor.step
  split_ifs with h1 h2
  · rfl
  · unfold Cursor.activeStep
    dsimp only
    split_ifs with h3
    · rfl
    · exact N6_3.total_reword _ _ _ t
  · unfold Cursor.connect
    dsimp only
    split_ifs with h4
    · rfl
    · exact total_atNewRoot hk hw _ t

/-- **Every cursor word of a pass has the totals of the pass word.** -/
theorem total_cursor (p : Pass) (hk : 0 < p.k) (hord : ∀ n, (p.cursor n).w.ordered) (n : ℕ)
    (t : Side) : (p.cursor n).w.total t = (p.cursor 0).w.total t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : p.cursor (n + 1) = (p.cursor n).step p.k p.side :=
      Function.iterate_succ_apply' (fun c : Cursor => c.step p.k p.side) n _
    rw [e, total_step _ hk _ (hord n), ih]

/-- **At the last connector the left weight at the root is the left total.** -/
theorem cum_left_zero_of_last {w : Word} (hw : w.ordered)
    (hE : w.sites .left ∩ Side.left.ray = ∅) : w.cum .left 0 = w.total .left := by
  have hS : w.marks.Finite := N7_1H.finite_marks w
  obtain ⟨M, hM⟩ := (hS.image fun z : ℝ => |z|).bddAbove
  have hM0 : 0 ≤ M := by
    have h0 : |(0 : ℝ)| ≤ M := hM ⟨0, mem_insert _ _, rfl⟩
    rwa [abs_zero] at h0
  rw [← N8_2FarCum.cum_left_const hw hE hM0]
  exact cum_eq_total fun p hp => hM ⟨p.1, mem_marks_of_mem hp, rfl⟩

/-! ### The left total of the left pass word, and the last-connector facts -/

/-- On a valid wall the jump at a step is its displacement. -/
theorem val_sub_prior {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.val (u.pos i) - u.prior (u.pos i) = u.diff i := by
  have hj : ∀ j ∈ (Finset.univ : Finset u.Idx), j ≠ i →
      ((if u.pos j ≤ u.pos i then u.diff j else 0) -
        (if u.pos j < u.pos i then u.diff j else 0)) = 0 := by
    intro j _ hji
    have hne : u.pos j ≠ u.pos i := fun h => hji (hu.1.injective h)
    by_cases h : u.pos j < u.pos i
    · rw [if_pos h.le, if_pos h, sub_self]
    · rw [if_neg (fun h' => h (lt_of_le_of_ne h' hne)), if_neg h, sub_self]
  unfold Wall.val Wall.prior
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i hj (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- **The left pass word has left total `-2 + top`** (IG: "final totals `-2-w`" for top `-w`). -/
theorem total_passWord_left (k : ℝ) {u : Wall} (hu : u.valid) :
    (passWord k .left u).total .left = -2 + u.top := by
  rw [total_eq', atSide_left', N8_2Wall.passWord_left]
  show (((u.change fun x => -2 + x).marks .left).map Prod.snd).sum = -2 + u.top
  have e : ((u.change fun x => -2 + x).marks .left).map Prod.snd =
      (-2 + u.bottom) :: u.steps.map (fun x => (-2 + u.val x.1) - (-2 + u.prior x.1)) := by
    simp only [Wall.marks, Wall.change, List.map_cons, List.map_map] <;> rfl
  have hs : (u.steps.map fun x => (-2 + u.val x.1) - (-2 + u.prior x.1)).sum =
      (u.steps.map Prod.snd).sum := by
    rw [← N8_2Wall.sum_get, ← N8_2Wall.sum_get]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := val_sub_prior hu i
    simp only [Wall.pos, Wall.diff] at h
    show (-2 + u.val (u.steps.get i).1) - (-2 + u.prior (u.steps.get i).1) = (u.steps.get i).2
    linarith
  rw [e, List.sum_cons, hs, N8_2Wall.top_eq]
  ring

/-- **At the last connector of the original left pass the left weight at the root is `-2 + top`.** -/
theorem last_left_weight {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) {p : Pass}
    (hpk : p.k = k) (hps : p.side = .left) (hpu : p.data = u)
    (hord : ∀ n, (p.cursor n).w.ordered) {n : ℕ}
    (hE : (p.cursor n).w.sites .left ∩ Side.left.ray = ∅) :
    (p.cursor n).w.cum .left 0 = -2 + u.top := by
  have hk' : 0 < p.k := by
    rw [hpk]
    exact hk.1
  rw [cum_left_zero_of_last (hord n) hE, total_cursor p hk' hord n .left]
  show (passWord p.k p.side p.data).total .left = -2 + u.top
  rw [hpk, hps, hpu]
  exact total_passWord_left k hu

/-- **C2 word facts (a) and (c).** With `top < 0`, the far weight `c = -2 * top` of the changed wall
(`N8_2Up.passWord_changeTop`) and `B = -2 - top`, the hypotheses `hl0` and `hfar` of
`N8_2FarCum.protected_far_last` hold at the last connector. Only `hmid` (right cumulatives at least
`avoid k`: IG "`t` along the middle", 7.3 shieldorder) remains. -/
theorem last_facts {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) (htop : u.top < 0)
    {p : Pass} (hpk : p.k = k) (hps : p.side = .left) (hpu : p.data = u)
    (hord : ∀ n, (p.cursor n).w.ordered) {n : ℕ}
    (hE : (p.cursor n).w.sites .left ∩ Side.left.ray = ∅) :
    (p.cursor n).w.cum .left 0 ≤ -2 - avoid k ∧
      (-2 < (p.cursor n).w.cum .left 0 + -2 * u.top ∧
        (p.cursor n).w.cum .left 0 + -2 * u.top ≤ -2 - u.top) := by
  rw [last_left_weight hk hu hpk hps hpu hord hE]
  unfold avoid
  have h4 := hk.2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The far word at the last connector is protected, modulo `hmid`.** -/
theorem protected_at_last {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) (htop : u.top < 0)
    {p : Pass} (hpk : p.k = k) (hps : p.side = .left) (hpu : p.data = u)
    (hord : ∀ n, (p.cursor n).w.ordered) {n : ℕ}
    (hE : (p.cursor n).w.sites .left ∩ Side.left.ray = ∅) {xf : ℝ} (hxf : xf < 0)
    (hmid : ∀ q, 0 ≤ q → avoid k ≤ (p.cursor n).w.cum .right q) :
    N8_2Cap.Protected k (-2 - u.top)
      ((farLeft (p.cursor n).w xf (-2 * u.top)).atNewRoot k xf) := by
  obtain ⟨ha, hc1, hc2⟩ := last_facts hk hu htop hpk hps hpu hord hE
  exact N8_2FarCum.protected_far_last hk.1 (hord n) hxf hE ha hmid ⟨hc1, hc2⟩

/-- **The same, from the 7.3 pass-word invariant.** `hok` is N1's `PassWordOK k .left` (7.3 drafts,
`N7_3Base.PassWordOK`: ordered, and right cumulatives at least `avoid k` on `[0, ∞)`), unfolded, at
every cursor word. N1 proves it almost surely along every pass as `CursorGeom.word_ok`
(`cursorGeom_beginPass`, `ae_step_geom_and_count`). -/
theorem protected_at_last_of_ok {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid)
    (htop : u.top < 0) {p : Pass} (hpk : p.k = k) (hps : p.side = .left) (hpu : p.data = u)
    (hok : ∀ n, (p.cursor n).w.ordered ∧ ∀ r, 0 ≤ r → avoid k ≤ (p.cursor n).w.cum .right r)
    {n : ℕ} (hE : (p.cursor n).w.sites .left ∩ Side.left.ray = ∅) {xf : ℝ} (hxf : xf < 0) :
    N8_2Cap.Protected k (-2 - u.top)
      ((farLeft (p.cursor n).w xf (-2 * u.top)).atNewRoot k xf) :=
  protected_at_last hk hu htop hpk hps hpu (fun m => (hok m).1) hE hxf (hok n).2

end IGBlueprint.Lib.N8_2Totals
