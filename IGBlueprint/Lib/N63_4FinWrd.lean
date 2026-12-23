import IGBlueprint.Lib.N63_4FinPos

/-!
# Node 63.4: the words of the two corners

At a landing in `(-2, -1)` with the integer `-1` and `p = θ/2π`, in the unit `λ = lam (16/5)`: the slit data are `(p-1)·4λ/5` beyond the
western corner, bounded by `λ` in absolute value after the shift by one period `4λ/5` on the eastern side. `eastWord : EastWord`;
`west_cum`: the western word has the reading `-1-(1+p)·4/5 ≤ -2` at `0⁺`, and no mark beyond.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N62_7Fin (Slit old_eq slit_valid viewed_valid)

variable {θ : ℝ} {g : HField}

theorem arr_valid : (arr θ g).b.valid := N47_2Fin.outerSteps_valid 5 _

/-- The angle data of the arrival. -/
theorem angle_value {y : ℝ} (hy : y ≠ 0) : (arr θ g).angleData.value y =
    if y < 0 then (θ/(2*π) - 1) * lam 5 else θ/(2*π) * lam 5 := out5 θ hy

/-- The slit data beyond the corners. -/
theorem slit_out (S : Slit (arr θ g).stem (arr θ g).z (arr θ g).x (arr θ g).port (arr θ g).seam) {t : ℝ}
    (ht : t < (arr θ g).port .left ∨ (arr θ g).port .right < t) (h : t ∉ (arr θ g).slitData.changes) :
    ∃ y : ℝ, y ≠ 0 ∧ y = (hf (arr θ g).stem t).re ∧
      (arr θ g).slitData.value t = if y < 0 then (θ/(2*π) - 1) * lam 5 else θ/(2*π) * lam 5 := by
  have h7 : t ∉ Icc ((arr θ g).port .left) ((arr θ g).port .right) := fun h => by
    rcases ht with h6 | h6
    · exact absurd h.1 (not_le.2 h6)
    · exact absurd h.2 (not_le.2 h6)
  have hv : (value ((arr θ g).stem.hydroChart (realPt t))).re = (hf (arr θ g).stem t).re := by rw [S.f_real, value_pt]
  have h8 : (hf (arr θ g).stem t).re ∉ (arr θ g).b.changes := fun h' => h
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h', old_eq S h7 hv⟩))))
  have h9 : (hf (arr θ g).stem t).re ≠ 0 := fun h0 => h8 (by rw [h0]; exact Finset.mem_insert_self _ _)
  refine ⟨_, h9, rfl, ?_⟩
  show (if t < (arr θ g).corners.1 ∨ (arr θ g).corners.2 < t then _ else _) = _
  rw [ite_eq_left (show t < (arr θ g).corners.1 ∨ (arr θ g).corners.2 < t from ht), hv]
  exact angle_value h9

/-- The slit data on the banks, for the integer `-1`. -/
theorem slit_in (hi : (arr θ g).index = -1) {t : ℝ} (ht : (arr θ g).port .left ≤ t ∧ t ≤ (arr θ g).port .right) :
    (arr θ g).slitData.value t = if t < (arr θ g).seam then -(3/4) * lam 5 else -(9/4) * lam 5 := by
  obtain ⟨-, a2, a3, -⟩ := num5
  show (if t < (arr θ g).corners.1 ∨ (arr θ g).corners.2 < t then _ else _) = _
  have h1 : ¬ (t < (arr θ g).corners.1 ∨ (arr θ g).corners.2 < t) := not_or.2 ⟨not_lt.2 ht.1, not_lt.2 ht.2⟩
  rw [ite_eq_right h1, hi]
  show arriveHeight k5 (-1) _ = _
  unfold arriveHeight
  rw [a2, a3]
  split_ifs <;> simp only [Side.select] <;> push_cast <;> simp <;> ring

theorem shift_east (hi : (arr θ g).index = -1) : (arr θ g).cornerShift .right = lam 5 := by
  obtain ⟨-, a2, a3, -⟩ := num5
  unfold Arrival.cornerShift
  rw [hi]
  show -(1:ℝ) * lam k5 - arriveHeight k5 (-1) .right = _
  unfold arriveHeight
  rw [a2, a3]; simp only [Side.select]; push_cast; simp

theorem shift_west (hi : (arr θ g).index = -1) : (arr θ g).cornerShift .left = 2 * lam 5 := by
  obtain ⟨-, a2, a3, -⟩ := num5
  unfold Arrival.cornerShift
  rw [hi]
  show -(-1:ℝ) * lam k5 - arriveHeight k5 (-1) .left = _
  unfold arriveHeight
  rw [a2, a3]; simp only [Side.select]; push_cast; simp; ring

/-- The eastern data. -/
theorem east_value (hi : (arr θ g).index = -1) (y : ℝ) : ((arr θ g).singleData .right).value y =
    (arr θ g).slitData.value ((arr θ g).port .right + y) + lam 5 := by
  show (1:ℝ) * (arr θ g).slitData.value ((arr θ g).port .right + 1 * y) + 1 * (arr θ g).cornerShift .right = _
  rw [shift_east hi, one_mul, one_mul, one_mul]

theorem west_value (hi : (arr θ g).index = -1) (y : ℝ) : ((arr θ g).singleData .left).value y =
    -(arr θ g).slitData.value ((arr θ g).port .left - y) - 2 * lam 5 := by
  show (-1:ℝ) * (arr θ g).slitData.value ((arr θ g).port .left + (-1) * y) + (-1) * (arr θ g).cornerShift .left = _
  rw [shift_west hi, show (arr θ g).port .left + (-1) * y = (arr θ g).port .left - y by ring]; ring

theorem east_change {y : ℝ} (h : y ∉ ((arr θ g).singleData .right).changes) : (arr θ g).port .right + y ∉ (arr θ g).slitData.changes :=
  fun h' => h (Finset.mem_image.2 ⟨_, h', by show (1:ℝ) * _ = _; ring⟩)

/-- **The numbers of the eastern word.** -/
theorem eastWord : EastWord := by
  intro θ hθ g a hh S
  obtain ⟨p1, p2⟩ := frac_mem hθ
  obtain ⟨a1, a2, a3, -⟩ := num5
  have hi : (arr θ g).index = -1 := hh.index
  have hval : (arr θ g).b.valid := arr_valid
  have hbv : ((arr θ g).singleData .right).valid := viewed_valid (slit_valid S hval) .right _
  have hpp : (arr θ g).port .left < (arr θ g).port .right := S.mid.1.trans S.mid.2
  have hk : lam (arr θ g).k = lam 5 * (5/4) := a2
  have hx0 : (arr θ g).x < 0 := (show (arr θ g).x < -1 from hh.mem.2).trans (by norm_num)
  constructor
  · refine N62_5Fin.legal_of (k := (arr θ g).k) flow5 hbv (((arr θ g).singleData .right).changes.finite_toSet) fun y hy => ?_
    have h1 := east_change hy
    rw [hk, east_value hi]
    constructor
    · intro h0
      obtain ⟨z, -, -, e⟩ := slit_out S (.inr (by linarith : (arr θ g).port .right < (arr θ g).port .right + y)) h1
      rw [e]; split_ifs <;> nlinarith
    · intro h0
      by_cases h2 : (arr θ g).port .right + y < (arr θ g).port .left
      · obtain ⟨z, -, e1, e⟩ := slit_out S (.inl h2) h1
        rw [e, ite_eq_left (e1.trans_lt ((S.re_out.1 h2).trans hx0))]
        nlinarith
      · rw [slit_in hi ⟨not_lt.1 h2, by linarith⟩]
        split_ifs <;> nlinarith
  · obtain ⟨r, hr, hfar⟩ := N5_2Fin.exists_far ((arr θ g).singleWord .right) .left
    set R := max r ((arr θ g).port .right - (arr θ g).port .left) with hR
    have hR0 : 0 ≤ R := hr.trans (le_max_left _ _)
    show ((arr θ g).singleWord .right).total .left = _
    rw [N5_2Fin.total_eq_cum fun x hx => (hfar x hx).trans (le_max_left _ _)]
    have h1 := N5_2Fin.cum_left_lim (k := (arr θ g).k) flow5.1 hbv 0 0 hR0
    rw [zero_mul, add_zero, add_zero] at h1
    obtain ⟨z, ⟨h2, h3⟩, h4⟩ := ((N5_2Fin.eventually_limL hbv (-R)).and self_mem_nhdsWithin).exists
    have h4 : z < -R := h4
    have h5 : (arr θ g).port .right + z < (arr θ g).port .left := by
      have := le_max_right r ((arr θ g).port .right - (arr θ g).port .left); linarith
    obtain ⟨y, -, e1, e⟩ := slit_out S (.inl h5) (east_change h2)
    have h6 : y < 0 := e1.trans_lt ((S.re_out.1 h5).trans hx0)
    rw [← h3, east_value hi, e, ite_eq_left h6, hk] at h1
    show ((arr θ g).singleWord .right).cum .left R = _
    have h9 : lam 5 * ((5/4) * (1 + ((arr θ g).singleWord .right).cum .left R) + θ/(2*π)) = 0 := by
      have : ((arr θ g).singleWord .right).cum .left R = (((arr θ g).singleData .right).word (arr θ g).k 0 0).cum .left R := rfl
      rw [this]; linarith
    have h10 := (mul_eq_zero.1 h9).resolve_left a1.ne'
    unfold qe; linarith

/-- The western data on the right. -/
theorem west_pos (hh : Hit (arr θ g)) (S : Slit (arr θ g).stem (arr θ g).z (arr θ g).x (arr θ g).port (arr θ g).seam) {z : ℝ}
    (h4 : 0 < z) (h2 : z ∉ ((arr θ g).singleData .left).changes) :
    ((arr θ g).singleData .left).value z = -((θ/(2*π) - 1) * lam 5) - 2 * lam 5 := by
  have hx0 : (arr θ g).x < 0 := (show (arr θ g).x < -1 from hh.mem.2).trans (by norm_num)
  have h5 : (arr θ g).port .left - z < (arr θ g).port .left := by linarith
  have h6 : (arr θ g).port .left - z ∉ (arr θ g).slitData.changes := fun h' =>
    h2 (Finset.mem_image.2 ⟨_, h', by show (-1:ℝ) * _ = _; ring⟩)
  obtain ⟨y, -, e1, e⟩ := slit_out S (.inl h5) h6
  rw [west_value hh.index, e, ite_eq_left (e1.trans_lt ((S.re_out.1 h5).trans hx0))]

/-- **The western word** is illegal, and it has no mark on the right. -/
theorem west_word (hθ : θ ∈ Ico (π/2) (3*π/2)) (hh : Hit (arr θ g))
    (S : Slit (arr θ g).stem (arr θ g).z (arr θ g).x (arr θ g).port (arr θ g).seam) :
    ((arr θ g).singleWord .left).ordered ∧ ((arr θ g).singleWord .left).cum .right 0 ≤ -2 ∧
      ((arr θ g).singleWord .left).sites .right ∩ Side.right.ray = ∅ := by
  obtain ⟨p1, p2⟩ := frac_mem hθ
  obtain ⟨a1, a2, a3, -⟩ := num5
  have hbv : ((arr θ g).singleData .left).valid := viewed_valid (slit_valid S arr_valid) .left _
  have hk : lam (arr θ g).k = lam 5 * (5/4) := a2
  have hc : ∀ r, 0 ≤ r → ((arr θ g).singleWord .left).cum .right r = -1 - 4/5 * (1 + θ/(2*π)) := fun r hr => by
    have h1 := N5_2Fin.cum_right_lim (k := (arr θ g).k) flow5.1 hbv 0 0 hr
    rw [zero_mul, add_zero, add_zero] at h1
    obtain ⟨z, ⟨h2, h3⟩, h4⟩ := ((N5_2Fin.eventually_limR hbv r).and self_mem_nhdsWithin).exists
    have h4 : r < z := h4
    rw [← h3, west_pos hh S (hr.trans_lt h4) h2, hk] at h1
    have h9 : lam 5 * ((5/4) * (1 + ((arr θ g).singleWord .left).cum .right r) + (1 + θ/(2*π))) = 0 := by
      have : ((arr θ g).singleWord .left).cum .right r = (((arr θ g).singleData .left).word (arr θ g).k 0 0).cum .right r := rfl
      rw [this]; linarith
    have h10 := (mul_eq_zero.1 h9).resolve_left a1.ne'
    linarith
  refine ⟨N5_2.word_ordered _ _ _ _, by rw [hc 0 le_rfl]; linarith, eq_empty_of_forall_notMem ?_⟩
  rintro y ⟨h1, h2⟩
  have h2 : 0 < (1:ℝ) * y := h2
  rw [one_mul] at h2
  rcases (N5_2Fin.mem_sites_word (b := (arr θ g).singleData .left) (k := (arr θ g).k) (x := 0) (θ := 0)).1 h1 with h3 | ⟨-, h3, -⟩
  · exact h2.ne' h3
  rw [add_zero] at h3
  obtain ⟨z, ⟨h4, h5⟩, h6⟩ := ((N5_2Fin.eventually_limL hbv y).and (Ioo_mem_nhdsLT h2)).exists
  obtain ⟨z', ⟨h7, h8⟩, h9⟩ := ((N5_2Fin.eventually_limR hbv y).and self_mem_nhdsWithin).exists
  exact h3 (by rw [← h5, ← h8, west_pos hh S h6.1 h4, west_pos hh S (h2.trans h9) h7])

end IGBlueprint.Lib.N63_4Fin
