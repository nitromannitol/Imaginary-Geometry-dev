import IGBlueprint.Lib.N6_3Altered

/-!
# Node 6.3: the word of the line from `y` in the altered field

IG.tex 2376-2380. In the altered field (the word `pairWord w (y-e) y a`, `a = -2 - L - R`, with the
marks of `w` in `(-M, M)` and `y > M + 1`), the word of the angle-`0` line from `y` has seed
cumulatives `(L, R)`, the total left and right weights of `w`. So for a legal `w` it is ready and
strictly above `-2` on both sides at its seed. (The computation is that of
`N6_3Altered.equiv_altered`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3BWord
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N6_3Interval IGBlueprint.Lib.N6_3Collapse IGBlueprint.Lib.N6_3Adjacent
  IGBlueprint.Lib.N6_3FlowAdj IGBlueprint.Lib.N6_3Altered
  InteractingSLE.PiecewiseConstantBoundaryData

/-- **The seed cumulatives of the line from `y` in the altered field.** -/
theorem seed_cum {k : ℝ} (hk : 0 < k) {w : Word} {M y e : ℝ} (hM : ∀ x ∈ w.marks, |x| < M)
    (hy : M + 1 < y) (he : 0 < e) (he1 : e < 1) :
    ((N7_1H.stepsOf k (pairWord w (y - e) y (-2 - w.total .left - w.total .right))).word k y 0).cum
        .left 0 = w.total .left ∧
      ((N7_1H.stepsOf k (pairWord w (y - e) y (-2 - w.total .left - w.total .right))).word k y 0).cum
        .right 0 = w.total .right := by
  set L := w.total .left with hLdef
  set R := w.total .right with hRdef
  set a := -2 - L - R with hadef
  set w' := pairWord w (y - e) y a with hw'
  set b' := N7_1H.stepsOf k w' with hb'
  have hM0 : 0 < M := by
    have := hM 0 (N6_3Pair.mem_marks.2 (Or.inl rfl))
    rwa [abs_zero] at this
  set c := Real.pi / Real.sqrt k with hc
  have hc0 : c ≠ 0 := div_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 hk).ne'
  have hlam : InteractingSLE.sleLambda k = c := rfl
  have hval : b'.value = w'.heights k := rfl
  have hR' : ∀ t, M ≤ t → (w'.right.map fun m => if m.1 ≤ t then m.2 else 0).sum =
      R + ((if y - e ≤ t then a else 0) + (if y ≤ t then -a else 0)) := by
    intro t ht
    show ((w.right ++ [(y - e, a), (y, -a)]).map _).sum = _
    rw [List.map_append, List.sum_append, sum_right_le hM ht, ← hRdef]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  -- the three one-sided limits
  have hlimL : leftLim b'.value y = c * (1 + (R + a)) := by
    refine leftLim_of_const (p := y - e) (by linarith) fun t ht => ?_
    rw [hval, N7_1H.heights_eq, ite_eq_right (by linarith [ht.1]),
      hR' t (by linarith [ht.1]), ite_eq_left ht.1.le, ite_eq_right (by linarith [ht.2]),
      add_zero]
  have hlimR : rightLim b'.value y = c * (1 + R) := by
    refine rightLim_of_const (p := y + 1) (by linarith) fun t ht => ?_
    rw [hval, N7_1H.heights_eq, ite_eq_right (by linarith [ht.1]),
      hR' t (by linarith [ht.1]), ite_eq_left (by linarith [ht.1]),
      ite_eq_left ht.1.le]
    ring
  have hcwL : InteractingSLE.Sec4.cumWeightLeft k (leftLim b'.value y) = L := by
    rw [hlimL]
    unfold InteractingSLE.Sec4.cumWeightLeft
    rw [hlam, hadef]
    field_simp
    ring
  have hcwR : InteractingSLE.Sec4.cumWeightRight k (rightLim b'.value y) = R := by
    rw [hlimR]
    unfold InteractingSLE.Sec4.cumWeightRight
    rw [hlam]
    field_simp
    ring
  have hbv := N7_1H.stepsOf_valid k w'
  refine ⟨?_, ?_⟩
  · rw [N5_2.left_cum_height hk hbv y 0 le_rfl, sub_zero, zero_mul, add_zero]
    exact hcwL
  · rw [N5_2.right_cum_height hk hbv y 0 le_rfl, add_zero, zero_mul, add_zero]
    exact hcwR

/-- **The line from `y` in the altered field has a ready word, above `-2` at its seed.** -/
theorem seed_ready {k : ℝ} (hk : 0 < k) {w : Word} {M y e : ℝ} (hM : ∀ x ∈ w.marks, |x| < M)
    (hy : M + 1 < y) (he : 0 < e) (he1 : e < 1) (hL : -2 < w.total .left)
    (hR : -2 < w.total .right) :
    ((N7_1H.stepsOf k (pairWord w (y - e) y (-2 - w.total .left - w.total .right))).word k y 0).ready ∧
      ∀ s : Side, -2 <
        ((N7_1H.stepsOf k (pairWord w (y - e) y (-2 - w.total .left - w.total .right))).word k y 0).cum
          s 0 := by
  obtain ⟨h1, h2⟩ := seed_cum hk hM hy he he1
  have hs : ∀ s : Side, -2 <
      ((N7_1H.stepsOf k (pairWord w (y - e) y (-2 - w.total .left - w.total .right))).word k y 0).cum
        s 0 := by
    intro s
    cases s
    · rw [h1]; exact hL
    · rw [h2]; exact hR
  refine ⟨⟨N5_2.word_ordered _ k y 0, fun h => ?_⟩, hs⟩
  rcases (N15_1.threshold_iff_cum _).1 h with h | h
  · linarith [hs .left]
  · linarith [hs .right]

end IGBlueprint.Lib.N6_3BWord
