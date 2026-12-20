import IGBlueprint.Lib.N6_3FlowAdj

/-!
# Node 6.3: the line from `y` in the altered field against the adjacent chord

IG.tex 2376-2380. For a word `w` with marks in `(-M, M)`, an integer-like root `y > M + 1` and
`0 < e < 1`, the altered word `pairWord w (y-e) y a` with `a = -2 - L - R` (`L`, `R` the total left
and right weights of `w`) has height `-λ(1 + L)` on `(y-e, y)`, which is its height left of every
mark. So the word of the angle-`0` line from `y` in this field has seed cumulatives `(L, R)` and
total weight zero on the interval of its other marks, and its chord law is equivalent to the
adjacent `(L, R)` chord on curves missing the strip over `[-M-y, -e]`.

* `equiv_adjacent_gen`: `N6_3FlowAdj.equiv_adjacent_marks` without assuming that `a` is a mark;
* `equiv_flow_adjacent_gen`: the flow-line form without a jump at `y + a`;
* `equiv_altered`: the statement for the altered field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3Altered
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N6_3Interval IGBlueprint.Lib.N6_3Collapse IGBlueprint.Lib.N6_3Adjacent
  IGBlueprint.Lib.N6_3FlowAdj InteractingSLE.PiecewiseConstantBoundaryData

theorem right_mark {w : Word} {e : ℝ × ℝ} (he : e ∈ w.right) : e.1 ∈ w.marks := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
  exact mem_marks.2 (Or.inr (Or.inr ⟨i, rfl⟩))

theorem cum_const_of_zero {w : Word} {s : Side} (h : ∀ e ∈ w.atSide s, e.1 = 0) {r : ℝ}
    (hr : 0 ≤ r) : w.cum s r = w.cum s 0 := by
  rw [cum_eq, cum_eq]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have h1 : |e.1| ≤ r := by rw [h e he, abs_zero]; exact hr
  have h2 : |e.1| ≤ 0 := by rw [h e he, abs_zero]
  rw [ite_eq_left h1, ite_eq_left h2]

/-- **`equiv_adjacent_marks` without assuming that `a` is a mark.** -/
theorem equiv_adjacent_gen {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.ready) {a b ε : ℝ} (hb : b < 0) (hε : 0 < ε)
    (hmarks : ∀ t ∈ w.marks, t = 0 ∨ (a ≤ t ∧ t ≤ b))
    (hzero : w.cum .left (-a) = w.cum .left 0) :
    Equivalent ((chordal k w).restrict (MissS (Strip a b ε)))
      ((chordal k (Word.adjacent (w.cum .left 0) (w.cum .right 0))).restrict
        (MissS (Strip a b ε))) := by
  have hRz : ∀ e ∈ w.right, e.1 = 0 := by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
    have hnn : 0 ≤ w.xR i := hw.1.2.2.2 i
    rcases hmarks _ (right_mark he) with h | h
    · exact h
    · exfalso
      have : (w.right.get i).1 = w.xR i := rfl
      linarith [h.2]
  set S : Set ℝ := {t ∈ w.marks | t ≠ 0} with hSdef
  have hSf : S.Finite := (marks_finite w).subset fun t ht => ht.1
  rcases hSf.toFinset.eq_empty_or_nonempty with hS | hS
  · -- only the seed is marked: the word already has the adjacent cumulatives
    have h0 : ∀ t ∈ w.marks, t = 0 := fun t ht => by
      by_contra hne
      have := hSf.mem_toFinset.2 ⟨ht, hne⟩
      rw [hS] at this
      simp at this
    have heq : chordal k w = chordal k (Word.adjacent (w.cum .left 0) (w.cum .right 0)) := by
      refine N14_1.chordal_eq_of_cum hk hw.1 (N6_3.ordered_adjacent _ _) fun s r hr => ?_
      have hl : ∀ e ∈ w.atSide .left, e.1 = 0 := by
        intro e he
        rw [atSide_left] at he
        exact h0 _ (mem_marks_of_left he)
      have hr' : ∀ e ∈ w.atSide .right, e.1 = 0 := by
        intro e he
        rw [atSide_right] at he
        exact hRz e he
      cases s
      · rw [cum_const_of_zero hl hr, cum_adjacent _ _ _ hr]
        rfl
      · rw [cum_const_of_zero hr' hr, cum_adjacent _ _ _ hr]
        rfl
    rw [heq]
    exact equiv_refl _
  · set a' := hSf.toFinset.min' hS with ha'
    set b' := hSf.toFinset.max' hS with hb'
    have hmemS : ∀ t ∈ w.marks, t ≠ 0 → a' ≤ t ∧ t ≤ b' := fun t ht hne =>
      ⟨hSf.toFinset.min'_le t (hSf.mem_toFinset.2 ⟨ht, hne⟩),
        hSf.toFinset.le_max' t (hSf.mem_toFinset.2 ⟨ht, hne⟩)⟩
    have ha'S := hSf.mem_toFinset.1 (hSf.toFinset.min'_mem hS)
    have hb'S := hSf.mem_toFinset.1 (hSf.toFinset.max'_mem hS)
    have hab'I : a ≤ a' ∧ a' ≤ b := (hmarks a' ha'S.1).resolve_left ha'S.2
    have hbb'I : a ≤ b' ∧ b' ≤ b := (hmarks b' hb'S.1).resolve_left hb'S.2
    have hb'0 : b' < 0 := lt_of_le_of_lt hbb'I.2 hb
    have hab' : a' ≤ b' := hSf.toFinset.min'_le_max' hS
    have hmarks' : ∀ t ∈ w.marks, t = 0 ∨ (a' ≤ t ∧ t ≤ b') := fun t ht => by
      by_cases h : t = 0
      · exact Or.inl h
      · exact Or.inr (hmemS t ht h)
    have hzero' : w.cum .left (-a') = w.cum .left 0 := by
      rw [← hzero, cum_eq, cum_eq]
      congr 1
      refine List.map_congr_left fun e he => ?_
      rw [atSide_left] at he
      have hle : ∀ r, -a' ≤ r → |e.1| ≤ r := by
        intro r hr
        rcases hmarks' e.1 (mem_marks_of_left he) with h | h
        · rw [h, abs_zero]
          linarith
        · rw [abs_of_neg (by linarith [h.2])]
          linarith [h.1]
      rw [ite_eq_left (hle _ le_rfl), ite_eq_left (hle _ (by linarith [hab'I.1]))]
    have h := equiv_adjacent_marks hk hcomp hw hb'0 hab' hε ha'S.1 hmarks' hzero'
    have hsub : MissS (Strip a b ε) ⊆ MissS (Strip a' b' ε) :=
      fun c hc => Disjoint.mono_right (strip_mono hab'I.1 hbb'I.2) hc
    exact equiv_restrict_mono hsub h

/-- **The flow line from `y` against the adjacent word**, without a jump at `y + a`. -/
theorem equiv_flow_adjacent_gen {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {b : Steps} (hbv : b.valid) {y a e ε : ℝ} (he : 0 < e) (hae : a ≤ -e) (hε : 0 < ε)
    (hJ : ∀ j ∈ jumpSet b.value b.changes, j = y ∨ (y + a ≤ j ∧ j ≤ y - e))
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
  exact equiv_adjacent_gen hk hcomp hready (by linarith) hε hmarks hzero

theorem leftLim_of_const {f : ℝ → ℝ} {p z c : ℝ} (hpz : p < z) (h : ∀ t ∈ Ioo p z, f t = c) :
    leftLim f z = c := by
  unfold leftLim
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hpz] with t ht using (h t ht).symm

theorem rightLim_of_const {f : ℝ → ℝ} {z p c : ℝ} (hzp : z < p) (h : ∀ t ∈ Ioo z p, f t = c) :
    rightLim f z = c := by
  unfold rightLim
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hzp] with t ht using (h t ht).symm

theorem sum_right_le {w : Word} {M t : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (ht : M ≤ t) :
    (w.right.map fun m => if m.1 ≤ t then m.2 else 0).sum = w.total .right := by
  rw [N7_1H.total_eq, atSide_right]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have := (abs_lt.1 (hM _ (right_mark hm))).2
  rw [ite_eq_left (by linarith)]

theorem sum_left_lt {w : Word} {M t : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (ht : t ≤ -M) :
    (w.left.map fun m => if t < m.1 then m.2 else 0).sum = w.total .left := by
  rw [N7_1H.total_eq, atSide_left]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have := (abs_lt.1 (hM _ (mem_marks_of_left hm))).1
  rw [ite_eq_left (by linarith)]

/-- **The line from `y` in the altered field against the adjacent chord.** -/
theorem equiv_altered {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} {M y e ε : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (hy : M + 1 < y) (he : 0 < e)
    (he1 : e < 1) (hε : 0 < ε) (hL : -2 < w.total .left) (hR : -2 < w.total .right) :
    Equivalent ((chordal k ((N7_1H.stepsOf k (pairWord w (y - e) y
        (-2 - w.total .left - w.total .right))).word k y 0)).restrict
        (MissS (Strip (-M - y) (-e) ε)))
      ((chordal k (Word.adjacent (w.total .left) (w.total .right))).restrict
        (MissS (Strip (-M - y) (-e) ε))) := by
  set L := w.total .left with hLdef
  set R := w.total .right with hRdef
  set a := -2 - L - R with hadef
  set w' := pairWord w (y - e) y a with hw'
  set b' := N7_1H.stepsOf k w' with hb'
  have hM0 : 0 < M := by
    have := hM 0 (mem_marks.2 (Or.inl rfl))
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
  have hlimM : leftLim b'.value (-M) = -c * (1 + L) := by
    refine leftLim_of_const (p := -M - 1) (by linarith) fun t ht => ?_
    rw [hval, N7_1H.heights_eq, ite_eq_left (by linarith [ht.2])]
    show -c * (1 + (w.left.map fun m => if t < m.1 then m.2 else 0).sum) = _
    rw [sum_left_lt hM ht.2.le]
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
  have hJ : ∀ j ∈ jumpSet b'.value b'.changes, j = y ∨ (y + (-M - y) ≤ j ∧ j ≤ y - e) := by
    intro j hj
    have hj' : j ∈ w'.marks := by
      rw [← N7_1H.coe_marksF]
      exact (Finset.mem_filter.1 hj).1
    rcases mem_marks_pair.1 hj' with h | h | h
    · have := abs_lt.1 (hM j h)
      right
      constructor <;> linarith [this.1, this.2]
    · right
      rw [h]
      constructor <;> linarith
    · exact Or.inl h
  have hlim : leftLim b'.value (y + (-M - y)) = leftLim b'.value y := by
    rw [show y + (-M - y) = -M by ring, hlimM, hlimL, hadef]
    ring
  have h := equiv_flow_adjacent_gen hk hcomp (N7_1H.stepsOf_valid k w') he
    (show -M - y ≤ -e by linarith) hε hJ hlim (by rw [hcwL]; exact hL) (by rw [hcwR]; exact hR)
  rw [hcwL, hcwR] at h
  exact h

end IGBlueprint.Lib.N6_3Altered
