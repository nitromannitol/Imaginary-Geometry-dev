import IGBlueprint.Lib.N6_3FinFront
import IGBlueprint.Lib.N5_2FinK

/-!
# Node 15.4: a change of the boundary data on a compact interval away from the root

* `chordal_congr`: the chord from a root depends on step data only through its values;
* `gluing b b' t`: the data `b'` before `t` and `b` after `t`;
* `dom_side`: if `b`, `b'` agree outside `[a₀, a₁]`, which does not contain the root `0`, a null set
  of the chord of `b` is null for the chord of `b'` on the curves that miss a thin strip over
  `[a₀, a₁]`. The front moves through boxes centered on it, as in `N6_3Fin.dom_root`;
* **`dom_change`**: the same for data that agree outside `m ≤ |x| ≤ M`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Fin

theorem sign_lam_ne {k : ℝ} (hk : 0 < k) (s : Side) : s.sign * lam k ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (N4_3.lam_pos hk).ne'
  have := sign_sq' s
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- One-sided limits determine the cumulatives. -/
theorem cum_congr {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {x : ℝ}
    {s : Side} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ z in 𝓝 (s.sign * r + x), b.value z = b'.value z) :
    (b.word k x 0).cum s r = (b'.word k x 0).cum s r := by
  have h1 := cum_out hk hb x 0 s hr
  have h2 := cum_out hk hb' x 0 s hr
  have h3 : outL b.value s (s.sign * r + x) = outL b'.value s (s.sign * r + x) := by
    unfold outL
    rw [(lim_congr h).1, (lim_congr h).2]
  rw [h3, ← h2] at h1
  linarith [mul_left_cancel₀ (sign_lam_ne hk s) h1]

theorem chordal_congr {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) (x : ℝ)
    (h : b.value = b'.value) : chordal k (b.word k x 0) = chordal k (b'.word k x 0) :=
  N14_1.chordal_eq_of_cum hk (word_ordered _ _ _ _) (word_ordered _ _ _ _) fun _ _ hr =>
    cum_congr hk hb hb' hr (Eventually.of_forall fun z => congrFun h z)

/-- The data `b'` before `t`, the data `b` from `t` on. -/
def gluing (b b' : Steps) (t : ℝ) : Steps where
  value x := if x < t then b'.value x else b.value x
  changes := insert t (b.changes ∪ b'.changes)

theorem mem_gluing {b b' : Steps} {t x : ℝ} :
    x ∈ (gluing b b' t).changes ↔ x = t ∨ x ∈ b.changes ∨ x ∈ b'.changes := by
  show x ∈ insert t (b.changes ∪ b'.changes) ↔ _
  rw [Finset.mem_insert, Finset.mem_union]

theorem gluing_valid {b b' : Steps} (hb : b.valid) (hb' : b'.valid) (t : ℝ) :
    (gluing b b' t).valid := by
  intro x hx
  have hx' := mem_gluing.not.1 hx
  push Not at hx'
  obtain ⟨h1, h2, h3⟩ := hx'
  filter_upwards [hb x h2, hb' x h3, eventually_lt_iff h1] with z e1 e2 e3
  show (if z < t then b'.value z else b.value z) = if x < t then b'.value x else b.value x
  simp only [e3, e1, e2]

theorem gluing_eq {b b' : Steps} {t x : ℝ} (h : b.value x = b'.value x) :
    (gluing b b' t).value x = b.value x := by
  show (if x < t then b'.value x else b.value x) = _
  split_ifs
  · exact h.symm
  · rfl

/-- **A change on an interval on one side of the root.** -/
theorem dom_side {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {a₀ a₁ η : ℝ} (h01 : a₀ ≤ a₁) (h0 : 0 < a₀ - η ∨ a₁ + η < 0) (hη : 0 < η)
    (heq : ∀ x, x ∉ Icc a₀ a₁ → b.value x = b'.value x)
    (hr : ∀ s, -2 < (b.word k 0 0).cum s 0) :
    Dom k (strip (a₀ - η) (a₁ + η) η) (b.word k 0 0) (b'.word k 0 0) := by
  set A := strip (a₀ - η) (a₁ + η) η with hA
  have hAc : IsClosed A := (isCompact_strip _ _ _).isClosed
  have h0A : (0 : ℝ) ∉ Icc a₀ a₁ := fun h => by
    rcases h0 with h1 | h1 <;> linarith [h.1, h.2]
  have hcum0 : ∀ t s, -2 < ((gluing b b' t).word k 0 0).cum s 0 := fun t s => by
    rw [cum_congr hk (gluing_valid hb hb' t) hb le_rfl (by
      rw [mul_zero, add_zero]
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h0A] with z hz
      exact gluing_eq (heq z hz))]
    exact hr s
  let P : ℝ → ℝ → Prop := fun a c =>
    Dom k A ((gluing b b' a).word k 0 0) ((gluing b b' c).word k 0 0) ∧
    Dom k A ((gluing b b' c).word k 0 0) ((gluing b b' a).word k 0 0)
  have h01' : a₀ ≤ a₁ + η / 2 := by linarith
  have key : P a₀ (a₁ + η / 2) := by
    refine (isPreconnected_Icc (a := a₀) (b := a₁ + η / 2)).induction₂ P ?_ ?_ ?_ ⟨le_rfl, h01'⟩
      ⟨h01', le_rfl⟩
    · intro a ha
      have hfin : ((((b.changes ∪ b'.changes : Finset ℝ) : Set ℝ)) \ {a})ᶜ ∈ 𝓝 a :=
        ((Finset.finite_toSet _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 rfl
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hfin
      set r := min (ε / 2) (η / 2) with hrd
      have hr0 : 0 < r := lt_min (by linarith) (by linarith)
      have hr1 : r ≤ ε / 2 := min_le_left _ _
      have hr2 : r ≤ η / 2 := min_le_right _ _
      have hfar : ∀ x, x ∈ b.changes ∨ x ∈ b'.changes → |x - 0 - a| ≤ r → x = a := by
        intro x hx hxr
        by_contra hne
        have : x ∈ Metric.ball a ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          rw [sub_zero] at hxr
          linarith
        exact hball this ⟨Finset.mem_coe.2 (Finset.mem_union.2 hx), hne⟩
      have hbox : (oneBox a r).union ⊆ A :=
        oneBox_sub (by linarith [ha.1]) (by linarith [ha.2]) (by linarith)
      have hL : (oneBox a r).valid := oneBox_valid hr0 (by
        rcases h0 with h1 | h1
        · rw [abs_of_pos (by linarith [ha.1])]; linarith [ha.1]
        · rw [abs_of_neg (by linarith [ha.2])]; linarith [ha.2])
      have two : ∀ c d, |c - a| ≤ r / 4 → |d - a| ≤ r / 4 →
          Dom k A ((gluing b b' c).word k 0 0) ((gluing b b' d).word k 0 0) := by
        intro c d hc hd
        refine Dom.mono hbox (dom_of_box hk (comparison_steps hk (gluing_valid hb hb' c)
          (gluing_valid hb hb' d) hL ?_ ?_ (hcum0 c))) hAc
        · intro x hx
          have hx' : r < |x - 0 - a| := hx (show Fin 1 from 0)
          rw [sub_zero] at hx'
          show (if x < c then _ else _) = if x < d then _ else _
          rcases lt_abs.1 hx' with h | h
          · rw [ite_eq_right (c := x < c) (by have := (abs_le.1 hc).2; linarith),
              ite_eq_right (c := x < d) (by have := (abs_le.1 hd).2; linarith)]
          · rw [ite_eq_left (by have := (abs_le.1 hc).1; linarith),
              ite_eq_left (by have := (abs_le.1 hd).1; linarith)]
        · intro x hx i hi
          have hi' : |x - 0 - a| ≤ r := hi
          show |x - 0 - a| ≤ 1 / 4 * r
          have hmem : (x = c ∨ x ∈ b.changes ∨ x ∈ b'.changes) ∨
              (x = d ∨ x ∈ b.changes ∨ x ∈ b'.changes) := by
            rcases Finset.mem_union.1 hx with h | h
            · exact Or.inl (mem_gluing.1 h)
            · exact Or.inr (mem_gluing.1 h)
          rcases hmem with (h | h) | (h | h)
          · rw [sub_zero, h]; linarith
          · rw [hfar x h hi', sub_zero, sub_self, abs_zero]; positivity
          · rw [sub_zero, h]; linarith
          · rw [hfar x h hi', sub_zero, sub_self, abs_zero]; positivity
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.ball_mem_nhds a (show 0 < r / 4 by linarith)] with c hc
      have hc' : |c - a| ≤ r / 4 := by
        rw [Metric.mem_ball, Real.dist_eq] at hc; exact hc.le
      have ha' : |a - a| ≤ r / 4 := by rw [sub_self, abs_zero]; positivity
      exact ⟨two a c ha' hc', two c a hc' ha'⟩
    · intro a c d _ _ _ h1 h2
      exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
    · intro a c _ _ h
      exact ⟨h.2, h.1⟩
  have e0 : (gluing b b' a₀).value = b.value := funext fun x => by
    show (if x < a₀ then b'.value x else b.value x) = _
    split_ifs with h
    · exact (heq x fun h' => absurd h'.1 (not_le.2 h)).symm
    · rfl
  have e1 : (gluing b b' (a₁ + η / 2)).value = b'.value := funext fun x => by
    show (if x < a₁ + η / 2 then b'.value x else b.value x) = _
    split_ifs with h
    · rfl
    · exact heq x fun h' => h (by linarith [h'.2])
  intro S hS h
  rw [← chordal_congr hk (gluing_valid hb hb' _) hb 0 e0] at h
  rw [← chordal_congr hk (gluing_valid hb hb' _) hb' 0 e1]
  exact key.1 S hS h

/-- The closed strip over `m ≤ |x| ≤ M`. -/
def strips (m M η : ℝ) : Set Sph := strip (-M - η) (-m + η) η ∪ strip (m - η) (M + η) η

theorem isClosed_strips (m M η : ℝ) : IsClosed (strips m M η) :=
  (isCompact_strip _ _ _).isClosed.union (isCompact_strip _ _ _).isClosed

/-- **Changes away from the root and from infinity are not seen by the chords that miss a thin strip
over them.** -/
theorem dom_change {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {m M η : ℝ} (hmM : m ≤ M) (hη : 0 < η) (hηm : η < m)
    (heq : ∀ x, ¬(m ≤ |x| ∧ |x| ≤ M) → b.value x = b'.value x)
    (hr : ∀ s, -2 < (b.word k 0 0).cum s 0) :
    Dom k (strips m M η) (b.word k 0 0) (b'.word k 0 0) := by
  have hm : 0 < m := hη.trans hηm
  set g := gluing b b' 0 with hg
  have hgv : g.valid := gluing_valid hb hb' 0
  have hg0 : ∀ x, |x| < m → g.value x = b.value x := fun x hx =>
    gluing_eq (heq x fun h => absurd h.1 (not_le.2 hx))
  have hgr : ∀ s, -2 < (g.word k 0 0).cum s 0 := fun s => by
    rw [cum_congr hk hgv hb le_rfl (by
      rw [mul_zero, add_zero]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hm] with z hz
      exact hg0 z (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hz))]
    exact hr s
  have h1 : Dom k (strip (-M - η) (-m + η) η) (b.word k 0 0) (g.word k 0 0) :=
    dom_side hk hb hgv (by linarith) (Or.inr (by linarith)) hη (fun x hx => by
      symm
      show (if x < 0 then b'.value x else b.value x) = _
      split_ifs with h
      · refine (heq x fun h' => hx ?_).symm
        rw [abs_of_neg h] at h'
        exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
      · rfl) hr
  have h2 : Dom k (strip (m - η) (M + η) η) (g.word k 0 0) (b'.word k 0 0) :=
    dom_side hk hgv hb' hmM (Or.inl (by linarith)) hη (fun x hx => by
      show (if x < 0 then b'.value x else b.value x) = _
      split_ifs with h
      · rfl
      · refine heq x fun h' => hx ?_
        rwa [abs_of_nonneg (not_lt.1 h)] at h') hgr
  exact (h1.mono subset_union_left (isClosed_strips _ _ _)).trans
    (h2.mono subset_union_right (isClosed_strips _ _ _))

end IGBlueprint.Lib.N15_4Fin
