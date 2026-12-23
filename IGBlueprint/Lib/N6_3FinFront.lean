import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N5_2FinG
import IGBlueprint.Lib.N3_2Orders
import Mathlib.Topology.Connected.Clopen

/-!
# Node 6.3, final assembly: a word with an interval altered before a remote root

IG.tex 2373-2381. The word `w` has all its marks in `(-M, M)`, and `M < y`.

* `front k w y t`: the heights of `w` before `t`, the far left height of `w` on `[t, y)`, the far
  right height of `w` after `y`;
* **`dom_front`**: the chords from `0` in the heights of `w` and in the front `t` near `y` agree
  outside one box around `y`;
* **`dom_root`**: the chord from the root `y` in the front heights is dominated, outside a thin
  strip along `[-M, t]`, by the adjacent chord with the two totals of `w`. The front is moved to the
  left of all the marks through boxes centered on it (`IsPreconnected.induction₂`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

/-- The marks lie in `(-M, M)`. -/
def Within (w : Word) (M : ℝ) : Prop := ∀ m ∈ w.marks, |m| < M

theorem Within.pos {w : Word} {M : ℝ} (h : Within w M) : 0 < M := by
  have := h 0 ((N7_1H.mem_marks w 0).2 (Or.inl rfl))
  rwa [abs_zero] at this

theorem exists_within (w : Word) : ∃ M, Within w M := by
  obtain ⟨M, hM⟩ := ((N7_1H.finite_marks w).image fun x => |x|).bddAbove
  refine ⟨M + 1, fun m hm => ?_⟩
  have := hM (mem_image_of_mem _ hm)
  show |m| < M + 1
  have h2 : |m| ≤ M := this
  linarith

theorem sites_marks {w : Word} {s : Side} {x : ℝ} (hx : x ∈ w.sites s) : x ∈ w.marks := by
  obtain ⟨b, hb⟩ := hx
  refine (N7_1H.mem_marks w x).2 (Or.inr ?_)
  cases s with
  | left => exact Or.inl ⟨_, hb, rfl⟩
  | right => exact Or.inr ⟨_, hb, rfl⟩

theorem heights_left {w : Word} (hw : w.ordered) {M : ℝ} (hM : Within w M) (k : ℝ) {x : ℝ}
    (hx : x ≤ -M) : w.heights k x = -(lam k * (1 + w.total .left)) := by
  have h0 := hM.pos
  have hx0 : x < 0 := by linarith
  rw [N14_1.heights_of_unmarked_cum hw k (fun h => absurd (hM x h) (not_lt.2 (by
    rw [abs_of_neg hx0]; linarith))), ite_eq_left hx0, total_eq_cum (r := |x|)]
  · ring
  · intro z hz
    refine (hM z (sites_marks hz)).le.trans ?_
    rw [abs_of_neg hx0]; linarith

theorem heights_right {w : Word} (hw : w.ordered) {M : ℝ} (hM : Within w M) (k : ℝ) {x : ℝ}
    (hx : M ≤ x) : w.heights k x = lam k * (1 + w.total .right) := by
  have h0 := hM.pos
  have hx0 : 0 < x := by linarith
  rw [N14_1.heights_of_unmarked_cum hw k (fun h => absurd (hM x h) (not_lt.2 (by
    rw [abs_of_pos hx0]; linarith))), ite_eq_right (not_lt.2 hx0.le), total_eq_cum (r := |x|)]
  intro z hz
  refine (hM z (sites_marks hz)).le.trans ?_
  rw [abs_of_pos hx0]; linarith

/-- The word `w` with the interval `[t, y)` altered to the far left height. -/
def front (k : ℝ) (w : Word) (y t : ℝ) : Steps where
  value x := if x < t then w.heights k x else
    if x < y then -(lam k * (1 + w.total .left)) else lam k * (1 + w.total .right)
  changes := insert t (insert y (N7_1H.marksF w))

theorem eventually_lt_iff {x t : ℝ} (h : x ≠ t) : ∀ᶠ z in 𝓝 x, (z < t ↔ x < t) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    exact ⟨fun _ => h, fun _ => hz⟩
  · filter_upwards [Ioi_mem_nhds h] with z hz
    exact ⟨fun h' => absurd h' (not_lt.2 (le_of_lt hz)), fun h' => absurd h' (not_lt.2 h.le)⟩

theorem mem_front {k : ℝ} {w : Word} {y t x : ℝ} :
    x ∈ (front k w y t).changes ↔ x = t ∨ x = y ∨ x ∈ w.marks := by
  show x ∈ insert t (insert y (N7_1H.marksF w)) ↔ _
  rw [Finset.mem_insert, Finset.mem_insert, ← N7_1H.coe_marksF, Finset.mem_coe]

theorem front_valid (k : ℝ) (w : Word) (y t : ℝ) : (front k w y t).valid := by
  intro x hx
  have hx' := mem_front.not.1 hx
  push Not at hx'
  obtain ⟨h1, h2, h3⟩ := hx'
  have h4 := N7_1H.stepsOf_valid k w x (by
    show x ∉ N7_1H.marksF w
    rwa [← Finset.mem_coe, N7_1H.coe_marksF])
  filter_upwards [h4, eventually_lt_iff h1, eventually_lt_iff h2] with z e1 e2 e3
  have e1' : w.heights k z = w.heights k x := e1
  show (if z < t then w.heights k z else if z < y then _ else _) =
    if x < t then w.heights k x else if x < y then _ else _
  simp only [e1', e2, e3]

section Cums

variable {k : ℝ} (hk : 0 < k) {w : Word} {y t : ℝ}

include hk in
theorem front_cum_right (r : ℝ) (hr : 0 ≤ r) (hty : t < y) :
    ((front k w y t).word k y 0).cum .right r = w.total .right := by
  have h := cum_right_lim hk (front_valid k w y t) y 0 hr
  rw [limR_eq (c := lam k * (1 + w.total .right)) (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : r + y < z := hz
    show (if z < t then _ else if z < y then _ else _) = _
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)])] at h
  have := mul_left_cancel₀ (N4_3.lam_pos hk).ne' (h.trans (by ring :
    _ = lam k * (1 + w.total .right)))
  linarith

include hk in
theorem front_cum_left_zero (hty : t < y) :
    ((front k w y t).word k y 0).cum .left 0 = w.total .left := by
  have h := cum_left_lim hk (front_valid k w y t) y 0 le_rfl
  rw [limL_eq (c := -(lam k * (1 + w.total .left))) (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
      (show t < -0 + y by linarith))] with z hz hz2
    have hz' : z < -0 + y := hz
    have hz2' : t < z := hz2
    show (if z < t then _ else if z < y then _ else _) = _
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith)])] at h
  have := mul_left_cancel₀ (N4_3.lam_pos hk).ne' (show
    lam k * (1 + ((front k w y t).word k y 0).cum .left 0) = lam k * (1 + w.total .left) by linarith)
  linarith

include hk in
/-- Once the front is to the left of the marks, all the left cumulatives are the total. -/
theorem front_cum_left_far (hw : w.ordered) {M : ℝ} (hM : Within w M) (ht : t ≤ -M)
    (r : ℝ) (hr : 0 ≤ r) : ((front k w y t).word k y 0).cum .left r = w.total .left := by
  have h := cum_left_lim hk (front_valid k w y t) y 0 hr
  rw [limL_eq (c := -(lam k * (1 + w.total .left))) (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z < -r + y := hz
    show (if z < t then _ else if z < y then _ else _) = _
    by_cases h1 : z < t
    · rw [ite_eq_left h1, heights_left hw hM k (h1.le.trans ht)]
    · rw [ite_eq_right h1, ite_eq_left (by linarith)])] at h
  have := mul_left_cancel₀ (N4_3.lam_pos hk).ne' (show
    lam k * (1 + ((front k w y t).word k y 0).cum .left r) = lam k * (1 + w.total .left) by linarith)
  linarith

include hk in
theorem front_ready (hw : w.legal) (hty : t < y) : ((front k w y t).word k y 0).ready := by
  refine ready_of_cum (word_ordered _ k y 0) fun s => ?_
  cases s with
  | left => rw [front_cum_left_zero hk hty]; exact N6_3.total_gt hw .left
  | right => rw [front_cum_right hk 0 le_rfl hty]; exact N6_3.total_gt hw .right

include hk in
/-- The chord from the root in the far front is the adjacent chord with the two totals. -/
theorem front_chordal_far (hw : w.legal) {M : ℝ} (hM : Within w M) (ht : t ≤ -M) (hty : t < y) :
    chordal k ((front k w y t).word k y 0) = adjLaw k (w.total .left) (w.total .right) := by
  refine N14_1.chordal_eq_of_cum hk (word_ordered _ k y 0) (N37_3.adjacent_ready
    (N6_3.total_gt hw .left) (N6_3.total_gt hw .right)).1 ?_
  intro s r hr
  cases s with
  | left => rw [front_cum_left_far hk hw.1 hM ht r hr, N3_2.cum_adjacent_side _ _ _ hr]; rfl
  | right => rw [front_cum_right hk r hr hty, N3_2.cum_adjacent_side _ _ _ hr]; rfl

end Cums

/-! ### One box -/

/-- One box. -/
def oneBox (x r : ℝ) : Boxes := ⟨1, fun _ => x, fun _ => r⟩

theorem oneBox_valid {x r : ℝ} (h0 : 0 < r) (h1 : r < |x|) : (oneBox x r).valid :=
  ⟨fun _ => ⟨h0, h1⟩, fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩

/-- The closed strip of height `η` over `[a, b]`. -/
def strip (a b η : ℝ) : Set Sph :=
  pt '' {z : ℂ | 0 ≤ z.im ∧ z.im ≤ η ∧ a ≤ z.re ∧ z.re ≤ b}

theorem isCompact_strip (a b η : ℝ) : IsCompact (strip a b η) := by
  refine IsCompact.image ?_ OnePoint.continuous_coe
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h2 : IsClosed {z : ℂ | z.im ≤ η} := isClosed_le Complex.continuous_im continuous_const
    have h3 : IsClosed {z : ℂ | a ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h4 : IsClosed {z : ℂ | z.re ≤ b} := isClosed_le Complex.continuous_re continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (|a| + |b|) + |η|)).subset ?_
    rintro z ⟨h1, h2, h3, h4⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
    · refine abs_le.2 ⟨?_, ?_⟩
      · have := neg_abs_le a; have := abs_nonneg b; linarith
      · have := le_abs_self b; have := abs_nonneg a; linarith
    · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)

theorem closure_half_coe {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  by_contra hz
  have ho : IsOpen (pt '' {z : ℂ | z.im < 0}) := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨p, ⟨z', hz', rfl⟩, ⟨z'', hz'', he⟩⟩ := mem_closure_iff.1 h _ ho ⟨z, not_le.1 hz, rfl⟩
  have e : z'' = z' := OnePoint.coe_injective he
  have h1 : z'.im < 0 := hz'
  have h2 : (0 : ℝ) < z''.im := hz''
  rw [e] at h2
  exact lt_asymm h1 h2

theorem oneBox_sub {x r a b η : ℝ} (h1 : a ≤ x - r) (h2 : x + r ≤ b) (h3 : r ≤ η) :
    (oneBox x r).union ⊆ strip a b η := by
  rintro p ⟨hp, hne, i, hi⟩
  cases p using OnePoint.rec with
  | infty => exact absurd rfl hne
  | coe z =>
    have hi' : ‖z - (x : ℂ)‖ ≤ r := hi
    have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hi')
    have him := abs_le.1 ((Complex.abs_im_le_norm _).trans hi')
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      at hre him
    exact ⟨z, ⟨closure_half_coe hp, him.2.trans h3, by linarith [hre.1], by linarith [hre.2]⟩, rfl⟩

/-- **The front near the root is not seen from `0` outside one box around the root.** -/
theorem dom_front {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {M y t R : ℝ} (hM : Within w M)
    (hR : 0 < R) (hyR : R < y - M) (ht : y - R / 4 ≤ t) (hty : t < y) :
    ∃ L : Boxes, L.union ⊆ (oneBox y R).union ∧ IsClosed L.union ∧
      Dom k L.union ((front k w y t).word k 0 0) w ∧ Dom k L.union w ((front k w y t).word k 0 0) := by
  have h0 := hM.pos
  refine ⟨oneBox y R, subset_rfl, N61_1.isClosed_union _, ?_⟩
  have hnorm := N7_1N.norm_word hk hw.1
  have hfw : N7_1N.fw k w = (N7_1H.stepsOf k w).word k 0 0 := rfl
  have hv := N7_1H.stepsOf_valid k w
  have hval : ∀ x, (∀ i, (oneBox y R).r i < |x - 0 - (oneBox y R).x i|) →
      (front k w y t).value x = (N7_1H.stepsOf k w).value x := by
    intro x hx
    have hx' : R < |x - 0 - y| := hx (show Fin 1 from 0)
    show (if x < t then w.heights k x else if x < y then _ else _) = w.heights k x
    rcases lt_abs.1 hx' with h | h
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), heights_right hw.1 hM k (by linarith)]
    · rw [ite_eq_left (by linarith)]
  have hmark : ∀ x ∈ w.marks, R < |x - 0 - y| := fun x hx => by
    have := (abs_lt.1 (hM x hx)).2
    rw [abs_of_neg (by linarith)]
    linarith
  have hconf : ∀ x, x = t ∨ x = y ∨ x ∈ w.marks → ∀ i, |x - 0 - (oneBox y R).x i| ≤ (oneBox y R).r i →
      |x - 0 - (oneBox y R).x i| ≤ 1 / 4 * (oneBox y R).r i := by
    intro x hx i hi
    show |x - 0 - y| ≤ 1 / 4 * R
    rcases hx with rfl | rfl | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [sub_zero, sub_self, abs_zero]; positivity
    · exact absurd hi (not_le.2 (hmark x hx))
  have hL : (oneBox y R).valid := oneBox_valid hR (by rw [abs_of_pos (by linarith)]; linarith)
  have hcum : ∀ s, -2 < ((N7_1H.stepsOf k w).word k 0 0).cum s 0 := fun s => by
    rw [← hfw, hnorm.2.1 s 0]
    exact hw.2 s 0 le_rfl
  have hmF : ∀ x ∈ (N7_1H.stepsOf k w).changes, x ∈ w.marks := fun x hx => by
    rw [← N7_1H.coe_marksF]; exact hx
  have C2 := comparison_steps hk hv (front_valid k w y t) (x₀ := 0) hL (fun x hx => (hval x hx).symm)
    (fun x hx => hconf x (by
      rcases Finset.mem_union.1 hx with h | h
      · exact Or.inr (Or.inr (hmF x h))
      · exact mem_front.1 h)) hcum
  have C1 := comparison_steps hk (front_valid k w y t) hv (x₀ := 0) hL hval
    (fun x hx => hconf x (by
      rcases Finset.mem_union.1 hx with h | h
      · exact mem_front.1 h
      · exact Or.inr (Or.inr (hmF x h)))) (fun s => by
        rw [C2.2.2.2.2.2.2.2.1 s |>.symm]; exact hcum s)
  have D1 := dom_of_box hk C1
  have D2 := dom_of_box hk C2
  rw [← hfw] at D1 D2
  have hc := hnorm.2.2
  constructor
  · intro S hS h; rw [← hc]; exact D1 S hS h
  · intro S hS h; rw [← hc] at h; exact D2 S hS h

/-- **The chord from the root in the front heights is dominated by the adjacent chord outside a
thin strip.** -/
theorem dom_root {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {M y t η : ℝ} (hM : Within w M)
    (hη : 0 < η) (hty : t < y) (hMt : -M ≤ t) {S : Set Curve} (hS : MeasurableSet S)
    (h0 : adjLaw k (w.total .left) (w.total .right) S = 0) :
    chordal k ((front k w y t).word k y 0) (S ∩ Miss (strip (-M - η - y) (t + η - y) η)) = 0 := by
  set A := strip (-M - η - y) (t + η - y) η with hA
  have hAc : IsClosed A := (isCompact_strip _ _ _).isClosed
  let P : ℝ → ℝ → Prop := fun a b =>
    Dom k A ((front k w y a).word k y 0) ((front k w y b).word k y 0) ∧
    Dom k A ((front k w y b).word k y 0) ((front k w y a).word k y 0)
  have key : P (-M) t := by
    refine (isPreconnected_Icc (a := -M) (b := t)).induction₂ P ?_ ?_ ?_ ⟨le_rfl, hMt⟩ ⟨hMt, le_rfl⟩
    · intro a ha
      -- a radius that isolates `a` from the other marks
      have hfin : ((w.marks ∪ {y}) \ {a})ᶜ ∈ 𝓝 a :=
        (((N7_1H.finite_marks w).union (finite_singleton y)).subset
          sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hfin
      have hay : a < y := ha.2.trans_lt hty
      set r := min (min (ε / 2) (η / 2)) ((y - a) / 2) with hr
      have hr0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      have hr1 : r ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hr2 : r ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hr3 : r ≤ (y - a) / 2 := min_le_right _ _
      have hfar : ∀ x, x = y ∨ x ∈ w.marks → |x - y - (a - y)| ≤ r → x = a := by
        intro x hx hxr
        by_contra hne
        have : x ∈ Metric.ball a ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          have e : x - y - (a - y) = x - a := by ring
          rw [e] at hxr
          linarith
        exact hball this ⟨hx.symm.imp id id, hne⟩
      have hbox : (oneBox (a - y) r).union ⊆ A :=
        oneBox_sub (by linarith [ha.1]) (by linarith [ha.2]) (by linarith)
      have hL : (oneBox (a - y) r).valid := oneBox_valid hr0 (by
        rw [abs_of_neg (by linarith)]; linarith)
      -- two fronts near `a`
      have two : ∀ b c, |b - a| ≤ r / 4 → |c - a| ≤ r / 4 →
          Dom k A ((front k w y b).word k y 0) ((front k w y c).word k y 0) := by
        intro b c hb hc
        have hby : b < y := by have := (abs_le.1 hb).2; linarith
        refine Dom.mono hbox (dom_of_box hk (comparison_steps hk (front_valid k w y b)
          (front_valid k w y c) hL ?_ ?_ fun s => ?_)) hAc
        · intro x hx
          have hx' : r < |x - y - (a - y)| := hx (show Fin 1 from 0)
          have e : x - y - (a - y) = x - a := by ring
          rw [e] at hx'
          show (if x < b then _ else _) = if x < c then _ else _
          rcases lt_abs.1 hx' with h | h
          · rw [ite_eq_right (c := x < b) (by have := (abs_le.1 hb).2; linarith),
              ite_eq_right (c := x < c) (by have := (abs_le.1 hc).2; linarith)]
          · rw [ite_eq_left (by have := (abs_le.1 hb).1; linarith),
              ite_eq_left (by have := (abs_le.1 hc).1; linarith)]
        · intro x hx i hi
          have hi' : |x - y - (a - y)| ≤ r := hi
          show |x - y - (a - y)| ≤ 1 / 4 * r
          have e : x - y - (a - y) = x - a := by ring
          have hmem : (x = b ∨ x = y ∨ x ∈ w.marks) ∨ (x = c ∨ x = y ∨ x ∈ w.marks) := by
            rcases Finset.mem_union.1 hx with h | h
            · exact Or.inl (mem_front.1 h)
            · exact Or.inr (mem_front.1 h)
          rcases hmem with (h | h) | (h | h)
          · rw [e, h]; linarith
          · rw [hfar x h hi', sub_self, abs_zero]; positivity
          · rw [e, h]; linarith
          · rw [hfar x h hi', sub_self, abs_zero]; positivity
        · exact ((front_ready hk hw hby).2 |> fun _ => by
            cases s with
            | left => rw [front_cum_left_zero hk hby]; exact N6_3.total_gt hw .left
            | right => rw [front_cum_right hk 0 le_rfl hby]; exact N6_3.total_gt hw .right)
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.ball_mem_nhds a (show 0 < r / 4 by linarith)] with b hb
      have hb' : |b - a| ≤ r / 4 := by
        rw [Metric.mem_ball, Real.dist_eq] at hb; exact hb.le
      have ha' : |a - a| ≤ r / 4 := by rw [sub_self, abs_zero]; positivity
      exact ⟨two a b ha' hb', two b a hb' ha'⟩
    · intro a b c _ _ _ h1 h2
      exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
    · intro a b _ _ h
      exact ⟨h.2, h.1⟩
  refine key.1 S hS ?_
  rw [front_chordal_far hk hw hM le_rfl (hMt.trans_lt hty)]
  exact measure_mono_null inter_subset_left h0

end IGBlueprint.Lib.N6_3Fin
