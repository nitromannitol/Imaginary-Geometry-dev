import IGBlueprint.Lib.N6_3Adjacent
import IGBlueprint.Lib.N5_2WeightRead

/-!
# Node 6.3: the word of a flow line from `y` against the adjacent word

IG.tex 2376-2380 ("change the height on `(y-e,y)` [...] Then `B` differs from the adjacent word
only on `I`"). The word of the flow line from `y` at angle `0` lists the seed and the jumps of the
boundary data, moved to the chart `z ↦ z - y` (`N5_2.marks_flowWord`), and its cumulatives read
the boundary heights (`N5_2.left_cum_height`, `N5_2.right_cum_height`). If every jump other than
`y` lies in `[y + a, y - e]`, the leftmost one is at `y + a`, and the height just left of `y`
equals the height left of every jump, then the word has total weight zero in `[a, -e]`, and its
chord law is equivalent to the adjacent chord on curves missing the strip over `[a, -e]`.

* `equiv_adjacent_marks`: `N6_3Adjacent.equiv_adjacent` with its hypotheses on marks;
* `equiv_flow_adjacent`: the statement for the flow-line word `b.word k y 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3FlowAdj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N6_3Interval IGBlueprint.Lib.N6_3Collapse IGBlueprint.Lib.N6_3Adjacent
  InteractingSLE.PiecewiseConstantBoundaryData

/-- **`equiv_adjacent` with its hypotheses on marks.** -/
theorem equiv_adjacent_marks {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.ready) {a b ε : ℝ} (hb : b < 0) (hab : a ≤ b) (hε : 0 < ε)
    (ham : a ∈ w.marks) (hmarks : ∀ t ∈ w.marks, t = 0 ∨ (a ≤ t ∧ t ≤ b))
    (hzero : w.cum .left (-a) = w.cum .left 0) :
    Equivalent ((chordal k w).restrict (MissS (Strip a b ε)))
      ((chordal k (Word.adjacent (w.cum .left 0) (w.cum .right 0))).restrict
        (MissS (Strip a b ε))) := by
  have hin : ∀ e ∈ w.left, (a ≤ e.1 ∧ e.1 ≤ b) ∨ e.1 = 0 :=
    fun e he => (hmarks e.1 (mem_marks_of_left he)).symm
  have hR : ∀ e ∈ w.right, e.1 = 0 := by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
    have hnn : 0 ≤ w.xR i := hw.1.2.2.2 i
    rcases hmarks (w.xR i) (mem_marks.2 (Or.inr (Or.inr ⟨i, rfl⟩))) with h | h
    · exact h
    · exfalso
      linarith [h.2]
  exact equiv_adjacent hk hcomp hw hb hab hε (mem_inMarks_of hw.1 hb ham le_rfl hab) hin hR hzero

/-- **The flow line from `y` against the adjacent word.** If every jump of the boundary data other
than `y` lies in `[y + a, y - e]`, with one at `y + a`, and the height just left of `y` is the
height left of `y + a`, then the chord law of the word of the angle-`0` flow line from `y` is
equivalent to the adjacent chord with the heights at `y`, on curves missing the strip over
`[a, -e]`. -/
theorem equiv_flow_adjacent {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {b : Steps} (hbv : b.valid) {y a e ε : ℝ} (he : 0 < e) (hae : a ≤ -e) (hε : 0 < ε)
    (hJ : ∀ j ∈ jumpSet b.value b.changes, j = y ∨ (y + a ≤ j ∧ j ≤ y - e))
    (haJ : y + a ∈ jumpSet b.value b.changes)
    (hlim : leftLim b.value (y + a) = leftLim b.value y)
    (hL : -2 < InteractingSLE.Sec4.cumWeightLeft k (leftLim b.value y))
    (hR : -2 < InteractingSLE.Sec4.cumWeightRight k (rightLim b.value y)) :
    Equivalent ((chordal k (b.word k y 0)).restrict (MissS (Strip a (-e) ε)))
      ((chordal k (Word.adjacent (InteractingSLE.Sec4.cumWeightLeft k (leftLim b.value y))
        (InteractingSLE.Sec4.cumWeightRight k (rightLim b.value y)))).restrict
        (MissS (Strip a (-e) ε))) := by
  have hc0L : (b.word k y 0).cum .left 0 =
      InteractingSLE.Sec4.cumWeightLeft k (leftLim b.value y) := by
    rw [N5_2.left_cum_height hk hbv y 0 le_rfl, sub_zero, zero_mul, add_zero]
  have hc0R : (b.word k y 0).cum .right 0 =
      InteractingSLE.Sec4.cumWeightRight k (rightLim b.value y) := by
    rw [N5_2.right_cum_height hk hbv y 0 le_rfl, add_zero, zero_mul, add_zero]
  have hzero : (b.word k y 0).cum .left (-a) = (b.word k y 0).cum .left 0 := by
    rw [N5_2.left_cum_height hk hbv y 0 (show (0 : ℝ) ≤ -a by linarith),
      N5_2.left_cum_height hk hbv y 0 le_rfl, sub_neg_eq_add, sub_zero, hlim]
  have hready : (b.word k y 0).ready := by
    refine ⟨N5_2.word_ordered b k y 0, fun h => ?_⟩
    rcases (N15_1.threshold_iff_cum _).1 h with h | h
    · rw [hc0L] at h
      linarith
    · rw [hc0R] at h
      linarith
  have ham : a ∈ (b.word k y 0).marks := by
    refine (N5_2.marks_flowWord b k y 0 a).2 (Or.inr ?_)
    rw [add_comm]
    exact haJ
  have hmarks : ∀ t ∈ (b.word k y 0).marks, t = 0 ∨ (a ≤ t ∧ t ≤ -e) := by
    intro t ht
    rcases (N5_2.marks_flowWord b k y 0 t).1 ht with h | h
    · exact Or.inl h
    · rcases hJ (t + y) h with h1 | h1
      · left
        linarith
      · right
        constructor <;> linarith [h1.1, h1.2]
  rw [← hc0L, ← hc0R]
  exact equiv_adjacent_marks hk hcomp hready (by linarith) hae hε ham hmarks hzero

end IGBlueprint.Lib.N6_3FlowAdj
