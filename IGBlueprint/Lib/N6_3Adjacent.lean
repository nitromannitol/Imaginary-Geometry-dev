import IGBlueprint.Lib.N6_3Collapse
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 6.3: from an interval of marks to the adjacent word

IG.tex 2378-2380 ("Then `B` differs from the adjacent word only on `I`"). A ready word whose left
marks all lie in `[a, b]` (with `b < 0` and `a` a mark) or at `0`, whose right marks are at `0`,
and whose marks in `[a, b]` carry total weight zero, has a chord law equivalent to the adjacent
chord on curves missing the strip over `[a, b]`.

* `cum_collapseL_left`: after collapsing `[a, b]` the left cumulative is constant;
* `ordered_collapseL`: the collapsed word is ordered;
* `equiv_adjacent`: the equivalence with `Word.adjacent`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3Adjacent
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N6_3Interval IGBlueprint.Lib.N6_3Collapse

theorem cum_adjacent (l m : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (Word.adjacent l m).cum s r = s.select l m := by
  cases s
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ r then l else 0) = l
    simp [hr]
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ r then m else 0) = m
    simp [hr]

theorem cum_collapseL_right (w : Word) (a b r : ℝ) :
    (collapseL w a b).cum .right r = w.cum .right r := by
  rw [cum_eq, cum_eq, atSide_right, atSide_right]
  rfl

theorem cum_right_const {w : Word} (hR : ∀ e ∈ w.right, e.1 = 0) {r : ℝ} (hr : 0 ≤ r) :
    w.cum .right r = w.cum .right 0 := by
  rw [cum_eq, cum_eq, atSide_right]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have h1 : |e.1| ≤ r := by rw [hR e he, abs_zero]; exact hr
  have h2 : |e.1| ≤ 0 := by rw [hR e he, abs_zero]
  rw [ite_eq_left h1, ite_eq_left h2]

/-- **The left cumulative after collapsing** an interval of total weight zero is constant. -/
theorem cum_collapseL_left {w : Word} {a b : ℝ} (hb : b < 0) (hab : a ≤ b)
    (hin : ∀ e ∈ w.left, (a ≤ e.1 ∧ e.1 ≤ b) ∨ e.1 = 0)
    (hzero : w.cum .left (-a) = w.cum .left 0) {r : ℝ} (hr : 0 ≤ r) :
    (collapseL w a b).cum .left r = w.cum .left 0 := by
  set p : ℝ × ℝ → ℝ := fun e => if e.1 = 0 then e.2 else 0 with hp
  set q : ℝ × ℝ → ℝ := fun e => if e.1 = 0 then 0 else e.2 with hq
  set c : ℝ := if -a ≤ r then 1 else 0 with hc
  have ha0 : a < 0 := lt_of_le_of_lt hab hb
  have hcol : (collapseL w a b).cum .left r = (w.left.map fun e => p e + c * q e).sum := by
    rw [cum_eq, atSide_left]
    show ((w.left.map _).map _).sum = _
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e he => ?_
    dsimp only [Function.comp_apply]
    rcases hin e he with hI | h0
    · have hne : e.1 ≠ 0 := by linarith [hI.2]
      rw [ite_eq_left hI, abs_of_neg ha0]
      simp only [hp, hq, hc, ite_eq_right hne, zero_add]
      by_cases har : -a ≤ r
      · rw [ite_eq_left har, ite_eq_left har, one_mul]
      · rw [ite_eq_right har, ite_eq_right har, zero_mul]
    · have hnI : ¬ (a ≤ e.1 ∧ e.1 ≤ b) := fun h => by linarith [h.2]
      rw [ite_eq_right hnI]
      have h1 : |e.1| ≤ r := by rw [h0, abs_zero]; exact hr
      rw [ite_eq_left h1]
      simp only [hp, hq, ite_eq_left h0, mul_zero, add_zero]
  have hall : w.cum .left (-a) = (w.left.map fun e => p e + q e).sum := by
    rw [cum_eq, atSide_left]
    congr 1
    refine List.map_congr_left fun e he => ?_
    have h1 : |e.1| ≤ -a := by
      rcases hin e he with hI | h0
      · rw [abs_of_neg (by linarith [hI.2])]
        linarith [hI.1]
      · rw [h0, abs_zero]
        linarith
    rw [ite_eq_left h1]
    by_cases h0 : e.1 = 0
    · simp only [hp, hq, ite_eq_left h0, add_zero]
    · simp only [hp, hq, ite_eq_right h0, zero_add]
  have hnull : w.cum .left 0 = (w.left.map p).sum := by
    rw [cum_eq, atSide_left]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    by_cases h0 : e.1 = 0
    · have h1 : |e.1| ≤ 0 := by rw [h0, abs_zero]
      simp only [hp, ite_eq_left h1, ite_eq_left h0]
    · have h1 : ¬ |e.1| ≤ 0 := fun h => h0 (abs_nonpos_iff.1 h)
      simp only [hp, ite_eq_right h1, ite_eq_right h0]
  have hqs : (w.left.map q).sum = 0 := by
    have h := hzero
    rw [hall, hnull, List.sum_map_add] at h
    linarith
  rw [hcol, List.sum_map_add, List.sum_map_mul_left, hqs, mul_zero, add_zero, hnull]

/-- **The collapsed word is ordered.** -/
theorem ordered_collapseL {w : Word} (hw : w.ordered) {a b : ℝ} (hb : b < 0) (hab : a ≤ b)
    (hin : ∀ e ∈ w.left, (a ≤ e.1 ∧ e.1 ≤ b) ∨ e.1 = 0) : (collapseL w a b).ordered := by
  have ha0 : a < 0 := lt_of_le_of_lt hab hb
  have hval : ∀ e ∈ w.left, (if a ≤ e.1 ∧ e.1 ≤ b then a else e.1) = if e.1 = 0 then 0 else a := by
    intro e he
    rcases hin e he with hI | h0
    · have hne : e.1 ≠ 0 := by linarith [hI.2]
      rw [ite_eq_left hI, ite_eq_right hne]
    · have hnI : ¬ (a ≤ e.1 ∧ e.1 ≤ b) := fun h => by linarith [h.2]
      rw [ite_eq_right hnI, ite_eq_left h0, h0]
  obtain ⟨hL1, hL2, hR1, hR2⟩ := hw
  refine ⟨?_, ?_, hR1, hR2⟩
  · rw [antitone_xL_iff] at hL1 ⊢
    show (w.left.map _).Pairwise _
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hL1
    intro e f he hf hfe
    show (if a ≤ f.1 ∧ f.1 ≤ b then a else f.1) ≤ (if a ≤ e.1 ∧ e.1 ≤ b then a else e.1)
    rw [hval e he, hval f hf]
    by_cases he0 : e.1 = 0
    · rw [ite_eq_left he0]
      by_cases hf0 : f.1 = 0
      · rw [ite_eq_left hf0]
      · rw [ite_eq_right hf0]
        exact ha0.le
    · have hel : e.1 < 0 := by
        rcases hin e he with hI | h0
        · linarith [hI.2]
        · exact absurd h0 he0
      have hf0 : f.1 ≠ 0 := by linarith
      rw [ite_eq_right he0, ite_eq_right hf0]
  · rw [nonpos_xL_iff] at hL2 ⊢
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    show (if a ≤ f.1 ∧ f.1 ≤ b then a else f.1) ≤ 0
    rw [hval f hf]
    by_cases hf0 : f.1 = 0
    · rw [ite_eq_left hf0]
    · rw [ite_eq_right hf0]
      exact ha0.le

/-- **From an interval of marks to the adjacent word.** A ready word whose left marks lie in
`[a, b]` or at `0`, whose right marks lie at `0`, and whose marks in `[a, b]` carry total weight
zero, has a chord law equivalent to the adjacent chord with its initial cumulatives, on curves
missing the strip over `[a, b]`. -/
theorem equiv_adjacent {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.ready) {a b ε : ℝ} (hb : b < 0) (hab : a ≤ b) (hε : 0 < ε)
    (ha : a ∈ inMarks w a b)
    (hin : ∀ e ∈ w.left, (a ≤ e.1 ∧ e.1 ≤ b) ∨ e.1 = 0) (hR : ∀ e ∈ w.right, e.1 = 0)
    (hzero : w.cum .left (-a) = w.cum .left 0) :
    Equivalent ((chordal k w).restrict (MissS (Strip a b ε)))
      ((chordal k (Word.adjacent (w.cum .left 0) (w.cum .right 0))).restrict
        (MissS (Strip a b ε))) := by
  have hsep : ∀ t ∈ w.marks, t < a - -b / 2 ∨ (a ≤ t ∧ t ≤ b) ∨ b + -b / 2 < t := by
    intro t ht
    rcases mem_marks.1 ht with h | h | h
    · right; right
      rw [h]
      linarith
    · obtain ⟨c, hc⟩ := mem_range_xL.1 h
      rcases hin _ hc with hI | h0
      · exact Or.inr (Or.inl hI)
      · right; right
        rw [show t = 0 from h0]
        linarith
    · obtain ⟨i, rfl⟩ := h
      right; right
      rw [show w.xR i = 0 from hR _ (List.get_mem w.right i)]
      linarith
  have hcol := equiv_collapse hcomp hb hε (g := -b / 2) (by linarith) _ w hw rfl hsep ha
  have heq : chordal k (collapseL w a b) =
      chordal k (Word.adjacent (w.cum .left 0) (w.cum .right 0)) := by
    refine N14_1.chordal_eq_of_cum hk (ordered_collapseL hw.1 hb hab hin)
      (N6_3.ordered_adjacent _ _) fun s r hr => ?_
    cases s
    · rw [cum_collapseL_left hb hab hin hzero hr, cum_adjacent _ _ _ hr]
      rfl
    · rw [cum_collapseL_right, cum_right_const hR hr, cum_adjacent _ _ _ hr]
      rfl
  rw [heq] at hcol
  exact hcol

end IGBlueprint.Lib.N6_3Adjacent
