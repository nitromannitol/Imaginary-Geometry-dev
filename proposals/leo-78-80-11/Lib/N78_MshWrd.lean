import IGBlueprint.Lib.N78_MocWrd
import IGBlueprint.Lib.N15_2

/-!
# Node 78.1, `ShapeStep`: the word at the chosen corner

`shape_word`: for the word with the two weights `A`, `B` at the origin, the word of the slit at the chosen corner is legal, and its weight sum on the near bank is `0`.
The bound on the far side comes from the jump window: the boundary height at the landing point is inside the open window, so it is below `lam q` (chosen side right)
or above `-lam q` (chosen side left), and there is no other height between the landing point and the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Msh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q A B : ℝ} {z : ℂ}

theorem adj_value (hw : (Word.adjacent A B).legal) {y : ℝ} (hy : y ∉ (N7_1H.stepsOf q (Word.adjacent A B)).changes) :
    (N7_1H.stepsOf q (Word.adjacent A B)).value y = if y < 0 then -lam q * (1 + A) else lam q * (1 + B) := by
  have hy' : y ∉ (Word.adjacent A B).marks := by rw [← N7_1H.coe_marksF]; exact hy
  have e : (N7_1H.stepsOf q (Word.adjacent A B)).value y = (Word.adjacent A B).heights q y := rfl
  rw [e, N14_1.heights_of_unmarked_cum hw.1 q hy', N15_2.cum_adj A B .left (abs_nonneg _), N15_2.cum_adj A B .right (abs_nonneg _)]
  rfl

theorem period_pos (hq : flowing q) : 0 < period q := by
  have h1 : 0 < chi q := by
    have hs : 0 < √q := Real.sqrt_pos.2 hq.1
    have h2 : √q * √q = q := Real.mul_self_sqrt hq.1.le
    unfold chi QuantumZipper.chiC
    rw [sub_pos, div_lt_div_iff₀ two_pos hs, h2]
    linarith [hq.2]
  unfold period; positivity

/-- **The word at the chosen corner is legal and has the weight sum `0` on the near bank.** -/
theorem shape_word (hq : flowing q) (hw : (Word.adjacent A B).legal) {h : HField}
    (S : Slit (arr q (Word.adjacent A B) z h).stem z (arr q (Word.adjacent A B) z h).x (arr q (Word.adjacent A B) z h).port (arr q (Word.adjacent A B) z h).seam)
    (hj : (arr q (Word.adjacent A B) z h).jumpLaw) (hG : Goes (arr q (Word.adjacent A B) z h)) :
    (contWord q (Word.adjacent A B) z h).legal ∧
      ∀ t, 0 < t → t < |(arr q (Word.adjacent A B) z h).seam - (arr q (Word.adjacent A B) z h).port (arr q (Word.adjacent A B) z h).chosen| →
        (contWord q (Word.adjacent A B) z h).cum (arr q (Word.adjacent A B) z h).chosen.opp t = 0 := by
  have hR := (corner_word hq hw S hG).2
  set w := Word.adjacent A B with hwd
  set a := arr q w z h with ha
  have hl := N62_7Fin.lam_pos hq
  have hP := period_pos hq
  have hb : a.b.valid := N7_1H.stepsOf_valid q w
  have hv : a.slitData.valid := N62_7Fin.slit_valid S hb
  have hwin := hj.2.2.1
  obtain ⟨hreg, ht, hx⟩ := hG
  have hc : a.c = (N7_1H.stepsOf q w).value a.x := by
    show (N7_1H.stepsOf q w).value a.x + 0 * chi q = _
    rw [zero_mul, add_zero]
  have hxc : a.x ∉ (N7_1H.stepsOf q w).changes := hreg.2
  have hgen : ∀ t, t < a.corners.1 ∨ a.corners.2 < t → t ∉ a.slitData.changes →
      a.slitData.value t = (N7_1H.stepsOf q w).value (hfr a t) ∧ hfr a t ∉ (N7_1H.stepsOf q w).changes := fun t h1 h2 => by
    have h7 : t ∉ Icc (a.port .left) (a.port .right) := fun h => by
      rcases h1 with h6 | h6
      · exact absurd h.1 (not_le.2 h6)
      · exact absurd h.2 (not_le.2 h6)
    have h8 : hfr a t ∉ a.b.changes := fun h' => h2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h', N62_7Fin.old_eq S h7 rfl⟩))))
    refine ⟨?_, h8⟩
    show (if t < a.corners.1 ∨ a.corners.2 < t then (N7_1H.stepsOf q w).value (hfr a t) + 0 * chi q else _) = _
    rw [ite_eq_left h1, zero_mul, add_zero]
  have hout : ∀ t, (t < a.corners.1 → hfr a t < a.x) ∧ (a.corners.2 < t → a.x < hfr a t) := fun t => by
    have h := S.re_out (v := t)
    have e : hfr a t = (N59_2Fin.hf a.stem t).re := by unfold hfr; rw [S.f_real]; rfl
    rw [e]; exact h
  have hmid : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  have hin : ∀ t, a.corners.1 ≤ t → t ≤ a.corners.2 → a.slitData.value t = arriveHeight q a.index (if t < a.seam then .left else .right) := fun t h1 h2 => by
    show (if t < a.corners.1 ∨ a.corners.2 < t then _ else _) = _
    rw [ite_eq_right (not_or.2 ⟨not_lt.2 h1, not_lt.2 h2⟩)]; rfl
  by_cases hi : a.index ≤ 0
  · have hch : a.chosen = .right := ite_eq_left hi
    have h0 : a.index = 0 := by
      have : a.turns = (-a.index).toNat := ite_eq_left hi
      omega
    have hx' : 0 < a.x := by rw [hch] at hx; simpa [Side.sign] using hx
    have e : contWord q w z h = a.slitData.word q a.corners.2 0 := by
      show a.slitData.word q (a.port a.chosen) 0 = _
      rw [hch]; rfl
    have hr1 : arriveHeight q 0 .right = -lam q := by
      show -lam q + ((0:ℤ):ℝ) * period q = _
      simp
    have hr2 : arriveHeight q 0 .left = lam q - period q := by
      show lam q - period q + ((0:ℤ):ℝ) * period q = _
      simp
    have hcl : a.c < lam q := by
      have h1 := (hwin .right).2
      rw [h0] at h1
      have h2 : genuineJump a.k a.c 0 .right = 1 * (a.c - arriveHeight q 0 .right) := rfl
      have h3 : a.k = q := rfl
      rw [h2, hr1, h3] at h1
      linarith
    have hval : ∀ y < a.corners.2, y ∉ a.slitData.changes → a.slitData.value y < lam q := fun y h1 h2 => by
      by_cases h3 : y < a.corners.1
      · obtain ⟨h4, h5⟩ := hgen y (.inl h3) h2
        rcases lt_or_ge (hfr a y) 0 with h6 | h6
        · rw [h4]; exact (legal_value hq hw h5).2 h6
        · rw [h4, adj_value hw h5, ite_eq_right (not_lt.2 h6)]
          rw [hc, adj_value hw hxc, ite_eq_right (not_lt.2 hx'.le)] at hcl
          exact hcl
      · rw [hin y (not_lt.1 h3) h1.le, h0]
        split_ifs
        · rw [hr2]; linarith
        · rw [hr1]; linarith
    have hL : ∀ t, 0 ≤ t → -2 < (a.slitData.word q a.corners.2 0).cum .left t := fun t ht => by
      have h1 := N5_2Fin.cum_left_lim (k := q) hq.1 hv a.corners.2 0 ht
      obtain ⟨y, ⟨h2, h3⟩, h4⟩ := ((N5_2Fin.eventually_limL hv (-t + a.corners.2)).and self_mem_nhdsWithin).exists
      have h4 : y < -t + a.corners.2 := h4
      have h5 := hval y (by linarith) h2
      rw [h3] at h5
      nlinarith
    rw [hch] at hR
    rw [e] at hR ⊢
    refine ⟨⟨N5_2.word_ordered _ _ _ _, fun s r hr => by cases s; exacts [hL r hr, hR r hr]⟩, fun t ht0 ht1 => ?_⟩
    rw [hch] at ht1 ⊢
    have ht1 : t < |a.seam - a.corners.2| := ht1
    rw [abs_of_neg (by linarith [hmid.2])] at ht1
    have h1 := N5_2Fin.cum_left_lim (k := q) hq.1 hv a.corners.2 0 ht0.le
    obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limL hv (-t + a.corners.2)).and
      (Ioo_mem_nhdsLT (show a.seam < -t + a.corners.2 by linarith))).exists
    rw [hin y (hmid.1.trans h4.1).le (by linarith [h4.2]), ite_eq_right (not_lt.2 h4.1.le), h0, hr1] at h3
    rw [← h3, zero_mul, add_zero] at h1
    show (a.slitData.word q a.corners.2 0).cum .left t = 0
    have h5 : lam q * (a.slitData.word q a.corners.2 0).cum .left t = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hl.ne'
  · have hch : a.chosen = .left := ite_eq_right hi
    have h0 : a.index = 1 := by
      have : a.turns = (a.index - 1).toNat := ite_eq_right hi
      omega
    have hx' : a.x < 0 := by
      rw [hch] at hx
      have : 0 < (-1 : ℝ) * a.x := hx
      linarith
    have e : contWord q w z h = a.slitData.word q a.corners.1 0 := by
      show a.slitData.word q (a.port a.chosen) 0 = _
      rw [hch]; rfl
    have hr1 : arriveHeight q 1 .right = -lam q + period q := by
      show -lam q + ((1:ℤ):ℝ) * period q = _
      simp
    have hr2 : arriveHeight q 1 .left = lam q := by
      show lam q - period q + ((1:ℤ):ℝ) * period q = _
      simp
    have hcl : -lam q < a.c := by
      have h1 := (hwin .left).2
      rw [h0] at h1
      have h2 : genuineJump a.k a.c 1 .left = (-1) * (a.c - arriveHeight q 1 .left) := rfl
      have h3 : a.k = q := rfl
      rw [h2, hr2, h3] at h1
      linarith
    have hval : ∀ y > a.corners.1, y ∉ a.slitData.changes → -lam q < a.slitData.value y := fun y h1 h2 => by
      by_cases h3 : a.corners.2 < y
      · obtain ⟨h4, h5⟩ := hgen y (.inr h3) h2
        rcases lt_or_ge (hfr a y) 0 with h6 | h6
        · rw [h4, adj_value hw h5, ite_eq_left h6]
          rw [hc, adj_value hw hxc, ite_eq_left hx'] at hcl
          exact hcl
        · rw [h4, adj_value hw h5, ite_eq_right (not_lt.2 h6)]
          have := hw.2 .right 0 le_rfl
          rw [hwd, N15_2.cum_adj A B .right le_rfl] at this
          have : -2 < B := this
          nlinarith
      · rw [hin y h1.le (not_lt.1 h3), h0]
        split_ifs
        · rw [hr2]; linarith
        · rw [hr1]; linarith
    have hL : ∀ t, 0 ≤ t → -2 < (a.slitData.word q a.corners.1 0).cum .right t := fun t ht => by
      have h1 := N5_2Fin.cum_right_lim (k := q) hq.1 hv a.corners.1 0 ht
      obtain ⟨y, ⟨h2, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hv (t + a.corners.1)).and self_mem_nhdsWithin).exists
      have h4 : t + a.corners.1 < y := h4
      have h5 := hval y (by linarith) h2
      rw [h3] at h5
      nlinarith
    rw [hch] at hR
    rw [e] at hR ⊢
    refine ⟨⟨N5_2.word_ordered _ _ _ _, fun s r hr => by cases s; exacts [hR r hr, hL r hr]⟩, fun t ht0 ht1 => ?_⟩
    rw [hch] at ht1 ⊢
    have ht1 : t < |a.seam - a.corners.1| := ht1
    rw [abs_of_pos (by linarith [hmid.1])] at ht1
    have h1 := N5_2Fin.cum_right_lim (k := q) hq.1 hv a.corners.1 0 ht0.le
    obtain ⟨y, ⟨-, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hv (t + a.corners.1)).and
      (Ioo_mem_nhdsGT (show t + a.corners.1 < a.seam by linarith))).exists
    rw [hin y (by linarith [h4.1]) (h4.2.trans hmid.2).le, ite_eq_left h4.2, h0, hr2] at h3
    rw [← h3, zero_mul, add_zero] at h1
    show (a.slitData.word q a.corners.1 0).cum .right t = 0
    have h5 : lam q * (a.slitData.word q a.corners.1 0).cum .right t = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hl.ne'

end IGBlueprint.Lib.N78_Msh
