import IGBlueprint.Lib.N69_3FinNeb
import IGBlueprint.Lib.N59_1FinTrkCln

/-!
# Node 69.2, `BankStep`: the far bank of the slit in the coordinate of a copy

`far_loc`: near a point `y` which goes to the slit, off the near bank and the seam, the coordinate change is increasing, and the bank is the one of the side of `y`.
`far_read`: the readings at `y` are above `-2`, except for the right walk of the first copy on the right bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib

variable {a : Arrival} {i : ℕ}

/-- The point `y` goes to the slit, off the near bank and the seam. -/
structure FarAt (a : Arrival) (i : ℕ) (y : ℝ) : Prop where
  fin : fin a i y
  slit : imR a i y ∈ Ioo (a.port .left) (a.port .right)
  far : 0 < i → imR a i y ∉ uIcc a.seam (srcV a i)
  seam : imR a i y ≠ a.seam

/-- The source and the closing are on one side of the point. -/
theorem far_sign (hm : a.port .left < a.seam ∧ a.seam < a.port .right) (hi : i ≤ a.index.natAbs) {v : ℝ} (hv : v ∈ Ioo (a.port .left) (a.port .right)) :
    0 < gapV a i * (clsV a - v) := by
  have h1 : 0 < i → a.index ≠ 0 := fun h e => by rw [e] at hi; simp at hi; omega
  unfold gapV clsV srcV
  by_cases h0 : i = 0
  · by_cases hs : a.index < 0
    · simp only [hs, h0, ite_true]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith [hv.1])
    · simp only [hs, h0, ite_true, ite_false]; exact mul_pos (by linarith) (by linarith [hv.2])
  · by_cases hs : a.index < 0
    · simp only [hs, h0, ite_true, ite_false]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith [hv.1])
    · simp only [hs, h0, ite_false]; exact mul_pos (by linarith) (by linarith [hv.2])

/-- The coordinate change off the old pole. -/
theorem im_eq (hg : gapV a i ≠ 0) (hm : a.port .left < a.seam ∧ a.seam < a.port .right) (hi : i ≤ a.index.natAbs) {y : ℝ} (hf : fin a i y)
    (hv : imR a i y ∈ Ioo (a.port .left) (a.port .right)) : 0 < y * (imR a i y - srcV a i) ∨ imR a i y = srcV a i ∧ y = 0 := by
  have h1 := far_sign hm hi hv
  by_cases hl : i = a.index.natAbs
  · have h2 : imR a i y - srcV a i = y := by unfold imR; rw [ite_eq_left hl]; ring
    rw [h2]
    rcases eq_or_ne y 0 with h | h
    · right; exact ⟨by linarith, h⟩
    · left; exact mul_self_pos.2 h
  · have hex : gapV a i + y ≠ 0 := fun h => hf.resolve_left hl (by linarith)
    set t := imR a i y - srcV a i with ht
    have h2 : t * (gapV a i + y) = gapV a i * y := by
      rw [ht]; unfold imR; rw [ite_eq_right hl, add_sub_cancel_right]; exact div_mul_cancel₀ _ hex
    have h3 : clsV a - imR a i y = gapV a i - t := by rw [ht]; unfold gapV; ring
    rw [h3] at h1
    have h4 : y * (gapV a i - t) = gapV a i * t := by linarith
    rcases eq_or_ne t 0 with h | h
    · right; rw [h] at h2; rw [zero_mul] at h2
      exact ⟨by linarith, (mul_eq_zero.1 h2.symm).resolve_left hg⟩
    · left
      have h5 : (y * t) * (gapV a i * (gapV a i - t)) = (gapV a i * t) ^ 2 := by
        calc _ = (y * (gapV a i - t)) * (gapV a i * t) := by ring
          _ = _ := by rw [h4]; ring
      have h6 : 0 < (gapV a i * t) ^ 2 := by positivity
      rw [← h5] at h6
      exact pos_of_mul_pos_left h6 h1.le

theorem im_cont {y : ℝ} (hf : i = a.index.natAbs ∨ gapV a i + y ≠ 0) : ContinuousAt (imR a i) y := by
  unfold imR
  refine ContinuousAt.add ?_ continuousAt_const
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; exact continuousAt_id
  · simp only [ite_eq_right hi]
    exact (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) (hf.resolve_left hi)

/-- The coordinate change is increasing where the old pole is not between. -/
theorem im_mono (hg : gapV a i ≠ 0) {x y : ℝ} (hxy : x < y) (h : i = a.index.natAbs ∨ 0 < (gapV a i + x) * (gapV a i + y)) : imR a i x < imR a i y := by
  unfold imR
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; linarith
  · simp only [ite_eq_right hi]
    have h1 := h.resolve_left hi
    have hx : gapV a i + x ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl _ h1
    have hy : gapV a i + y ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
    have h2 := N69_3Fin.quot_diff hx hy
    have h3 : 0 < gapV a i ^ 2 * (y - x) / ((gapV a i + y) * (gapV a i + x)) := div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    linarith

variable {y : ℝ}

/-- **The far bank near a point.** -/
theorem far_loc (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hi : i ≤ a.index.natAbs) (h : FarAt a i y) : ∃ σ : Side, y ∈ σ.ray ∧
    imR a i y ∈ uIoo a.seam (a.port σ) ∧ (0 < i → σ = if a.index < 0 then .left else .right) ∧ turnN a i y = turnV a i ∧ ∃ δ > 0,
      (∀ x ∈ Ioo (y - δ) (y + δ), fin a i x ∧ imR a i x ∈ uIoo a.seam (a.port σ)) ∧ ContinuousOn (imR a i) (Ioo (y - δ) (y + δ)) ∧
        StrictMonoOn (imR a i) (Ioo (y - δ) (y + δ)) := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hg := gap_ne (i := i) hz.mid
  have hv := h.slit
  have hsgn := far_sign hm hi hv
  have hne : imR a i y ≠ srcV a i := fun e => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact h.seam (e.trans (by unfold srcV; rw [ite_eq_left h0]))
    · exact h.far h0 (by rw [e]; exact right_mem_uIcc)
  have hpos : 0 < y * (imR a i y - srcV a i) := (im_eq hg hm hi h.fin hv).resolve_right fun e => hne e.1
  have hm0 : 0 < i → a.index ≠ 0 := fun h e => by rw [e] at hi; simp at hi; omega
  -- the side
  obtain ⟨σ, h1, h2, h3⟩ : ∃ σ : Side, y ∈ σ.ray ∧ imR a i y ∈ uIoo a.seam (a.port σ) ∧ (0 < i → σ = if a.index < 0 then .left else .right) := by
    have hL : y < 0 → y ∈ Side.left.ray := fun h => show 0 < -1 * y by linarith
    have hR : 0 < y → y ∈ Side.right.ray := fun h => show 0 < 1 * y by linarith
    have iL : imR a i y < a.seam → imR a i y ∈ uIoo a.seam (a.port .left) := fun h => by rw [uIoo_of_gt hm.1]; exact ⟨hv.1, h⟩
    have iR : a.seam < imR a i y → imR a i y ∈ uIoo a.seam (a.port .right) := fun h => by rw [uIoo_of_lt hm.2]; exact ⟨h, hv.2⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have e : srcV a i = a.seam := by unfold srcV; rw [ite_eq_left h0]
      rw [e] at hpos hne
      rcases lt_or_gt_of_ne hne with h4 | h4
      · exact ⟨.left, hL (neg_of_mul_pos_left hpos (by linarith)), iL h4, fun h => absurd h0 h.ne'⟩
      · exact ⟨.right, hR (pos_of_mul_pos_left hpos (by linarith)), iR h4, fun h => absurd h0 h.ne'⟩
    · have hf := h.far h0
      by_cases hs : a.index < 0
      · have e : srcV a i = a.port .right := by unfold srcV; rw [ite_eq_right h0.ne', ite_eq_left hs]
        rw [e] at hpos hf
        rw [uIcc_of_le hm.2.le] at hf
        have h4 : imR a i y < a.seam := by by_contra hc; exact hf ⟨not_lt.1 hc, hv.2.le⟩
        exact ⟨.left, hL (neg_of_mul_pos_left hpos (by linarith)), iL h4, fun _ => (ite_eq_left hs).symm⟩
      · have e : srcV a i = a.port .left := by unfold srcV; rw [ite_eq_right h0.ne', ite_eq_right hs]
        rw [e] at hpos hf
        rw [uIcc_of_ge hm.1.le] at hf
        have h4 : a.seam < imR a i y := by by_contra hc; exact hf ⟨hv.1.le, not_lt.1 hc⟩
        exact ⟨.right, hR (pos_of_mul_pos_left hpos (by linarith)), iR h4, fun _ => (ite_eq_right hs).symm⟩
  -- the old pole is on the other side
  have hp : i = a.index.natAbs ∨ 0 < gapV a i * (gapV a i + y) := by
    by_cases hl : i = a.index.natAbs
    · exact Or.inl hl
    right
    have hex : gapV a i + y ≠ 0 := fun h' => h.fin.resolve_left hl (by linarith)
    have h4 : (clsV a - imR a i y) * (gapV a i + y) = gapV a i ^ 2 := by
      have h5 : (imR a i y - srcV a i) * (gapV a i + y) = gapV a i * y := by
        unfold imR; rw [ite_eq_right hl, add_sub_cancel_right]; exact div_mul_cancel₀ _ hex
      have h6 : clsV a = gapV a i + srcV a i := by unfold gapV; ring
      rw [h6]; linear_combination -h5
    have h7 : (gapV a i * (gapV a i + y)) * (gapV a i * (clsV a - imR a i y)) = gapV a i ^ 2 * gapV a i ^ 2 := by linear_combination gapV a i ^ 2 * h4
    have h8 : 0 < gapV a i ^ 2 * gapV a i ^ 2 := by positivity
    rw [← h7] at h8
    exact pos_of_mul_pos_left h8 hsgn.le
  refine ⟨σ, h1, h2, h3, ?_, ?_⟩
  · unfold turnN
    by_cases hl : i = a.index.natAbs
    · rw [ite_eq_left hl, add_zero]
    · have h4 := hp.resolve_left hl
      rw [ite_eq_right hl, ite_eq_right (fun h => absurd h4 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h.1.le (by linarith [h.2])))),
        ite_eq_right (fun h => absurd h4 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h.1.le (by linarith [h.2])))), add_zero]
  · have hN : ∀ᶠ x in 𝓝 y, i = a.index.natAbs ∨ 0 < gapV a i * (gapV a i + x) := by
      rcases hp with hl | hl
      · exact Eventually.of_forall fun _ => Or.inl hl
      · have hc : ContinuousAt (fun x : ℝ => gapV a i * (gapV a i + x)) y := by fun_prop
        exact (hc.eventually (lt_mem_nhds hl)).mono fun _ h => Or.inr h
    have hcy : ContinuousAt (imR a i) y := im_cont (hp.imp id fun h h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h)
    have hO : ∀ᶠ x in 𝓝 y, imR a i x ∈ uIoo a.seam (a.port σ) := hcy.eventually (isOpen_Ioo.mem_nhds h2)
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (hN.and hO)
    rw [Real.ball_eq_Ioo] at h4
    have h0 : ∀ x ∈ Ioo (y - δ) (y + δ), i = a.index.natAbs ∨ gapV a i + x ≠ 0 := fun x hx =>
      (h4 x hx).1.imp id fun h h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
    refine ⟨δ, hδ, fun x hx => ⟨(h0 x hx).imp id fun h h' => h (by linarith), (h4 x hx).2⟩, fun x hx => (im_cont (h0 x hx)).continuousWithinAt,
      fun x hx x' hx' hlt => im_mono hg hlt ?_⟩
    rcases (h4 x hx).1 with hl | h5
    · exact Or.inl hl
    rcases (h4 x' hx').1 with hl | h6
    · exact Or.inl hl
    right
    have h7 : 0 < gapV a i ^ 2 * ((gapV a i + x) * (gapV a i + x')) := by have := mul_pos h5 h6; nlinarith
    exact pos_of_mul_pos_right h7 (by positivity)

/-- **The readings on the far bank.** -/
theorem far_read (hk : flowing a.k) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hi : i ≤ a.index.natAbs)
    (h : FarAt a i y) {σ s : Side} (hσ : imR a i y ∈ uIoo a.seam (a.port σ)) (ht : turnN a i y = turnV a i)
    (h3 : 0 < i → σ = if a.index < 0 then .left else .right) (hex : ¬ (i = 0 ∧ s = .right ∧ σ = .right)) :
    -2 < (stp a i).reading a.k s.θ σ y := by
  have hl : 0 < lam a.k := N62_7Fin.lam_pos hk
  have hx : 0 < chi a.k := N31_5Fin.chi_pos hk
  have hπ := Real.pi_pos
  have hg := gap_ne (i := i) hz.mid
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hv : (stp a i).value y = a.slitData.value (imR a i y) - turnN a i y * period a.k - a.θ * chi a.k := stp_val hg h.fin
  have hP : period a.k = 2 * π * chi a.k := by unfold period; ring
  have hr : Side.right.θ = -(π / 2) := by simp only [Side.θ, Side.sign]; ring
  have hr' : Side.left.θ = π / 2 := by simp only [Side.θ, Side.sign]; ring
  have hin : a.slitData.value (imR a i y) = arriveHeight a.k a.index (if imR a i y < a.seam then .left else .right) :=
    ite_eq_right (not_or.2 ⟨not_lt.2 h.slit.1.le, not_lt.2 h.slit.2.le⟩)
  have hd : ∀ A : ℝ, 0 < A → -2 < -1 + (-lam a.k + A) / lam a.k := fun A hA => by
    rw [add_div, neg_div, div_self hl.ne']; linarith [div_pos hA hl]
  have hm0 : 0 < i → a.index ≠ 0 := fun h e => by rw [e] at hi; simp at hi; omega
  have hp := mul_pos hπ hx
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold Steps.reading
  rw [hv, ht, hθ, hr, hP, hin]
  -- the number of turns
  have htv : (turnV a i : ℝ) = a.index - (if a.index < 0 then -1 else 1) * i := by
    unfold turnV; split_ifs <;> push_cast <;> ring
  rw [htv]
  cases σ
  · rw [uIoo_of_gt hm.1] at hσ
    rw [ite_eq_left hσ.2, show arriveHeight a.k a.index .left = lam a.k - period a.k + a.index * period a.k from rfl, hP]
    have hj : 0 ≤ -(if a.index < 0 then (-1:ℝ) else 1) * i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]; simp
      · have h1 := h3 h0
        by_cases hs : a.index < 0
        · rw [ite_eq_left hs]; linarith
        · rw [ite_eq_right hs] at h1; exact absurd h1 (by decide)
    set j := (if a.index < 0 then (-1:ℝ) else 1)
    refine lt_of_lt_of_eq (hd ((-j * i) * (2 * π * chi a.k) + (if s = .left then π * chi a.k else 2 * π * chi a.k)) ?_) ?_
    · have := mul_nonneg hj (by linarith : 0 ≤ 2 * π * chi a.k)
      split_ifs <;> linarith
    · congr 2
      cases s
      · rw [hr', ite_eq_left rfl]; show _ = -1 * _; ring
      · rw [hr, ite_eq_right (by decide)]; show _ = -1 * _; ring
  · rw [uIoo_of_lt hm.2] at hσ
    rw [ite_eq_right (not_lt.2 hσ.1.le), show arriveHeight a.k a.index .right = -lam a.k + a.index * period a.k from rfl, hP]
    have hj : 0 < i → (1:ℝ) ≤ (if a.index < 0 then (-1:ℝ) else 1) * i := fun h0 => by
      have h1 := h3 h0
      have h2 : (1:ℝ) ≤ i := by exact_mod_cast h0
      by_cases hs : a.index < 0
      · rw [ite_eq_left hs] at h1; exact absurd h1 (by decide)
      · rw [ite_eq_right hs]; linarith
    have hj0 : 0 ≤ (if a.index < 0 then (-1:ℝ) else 1) * i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]; simp
      · linarith [hj h0]
    set j := (if a.index < 0 then (-1:ℝ) else 1)
    refine lt_of_lt_of_eq (hd ((j * i) * (2 * π * chi a.k) + (if s = .left then π * chi a.k else 0)) ?_) ?_
    · have h4 := mul_nonneg hj0 (by linarith : 0 ≤ 2 * π * chi a.k)
      cases s
      · rw [ite_eq_left rfl]; linarith
      · rw [ite_eq_right (by decide)]
        have h5 : 0 < i := Nat.pos_of_ne_zero fun h0 => hex ⟨h0, rfl, rfl⟩
        have := mul_le_mul_of_nonneg_right (hj h5) (by linarith : 0 ≤ 2 * π * chi a.k)
        linarith
    · congr 2
      cases s
      · rw [hr', ite_eq_left rfl]; show _ = 1 * _; ring
      · rw [hr, ite_eq_right (by decide)]; show _ = 1 * _; ring

/-- The far bank is open. -/
theorem far_open (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hi : i ≤ a.index.natAbs) (h : FarAt a i y) : ∀ᶠ x in 𝓝 y, FarAt a i x := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  obtain ⟨σ, -, -, h3, -, δ, hδ, h4, -, -⟩ := far_loc hz hi h
  filter_upwards [Ioo_mem_nhds (show y - δ < y by linarith) (show y < y + δ by linarith)] with x hx
  obtain ⟨h5, h6⟩ := h4 x hx
  have h7 : imR a i x ∈ Ioo (a.port .left) (a.port .right) ∧ imR a i x ≠ a.seam := by
    cases σ
    · rw [uIoo_of_gt hm.1] at h6; exact ⟨⟨h6.1, h6.2.trans hm.2⟩, h6.2.ne⟩
    · rw [uIoo_of_lt hm.2] at h6; exact ⟨⟨hm.1.trans h6.1, h6.2⟩, h6.1.ne'⟩
  refine ⟨h5, h7.1, fun h0 h8 => ?_, h7.2⟩
  have h9 := h3 h0
  unfold srcV at h8
  rw [ite_eq_right h0.ne'] at h8
  by_cases hs : a.index < 0
  · rw [ite_eq_left hs] at h8 h9; subst h9
    rw [uIoo_of_gt hm.1] at h6; rw [uIcc_of_le hm.2.le] at h8
    exact absurd h8.1 (not_le.2 h6.2)
  · rw [ite_eq_right hs] at h8 h9; subst h9
    rw [uIoo_of_lt hm.2] at h6; rw [uIcc_of_ge hm.1.le] at h8
    exact absurd h8.2 (not_le.2 h6.1)

/-- The data are constant near a point of the far bank. -/
theorem far_val (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hi : i ≤ a.index.natAbs) (h : FarAt a i y) :
    ∀ᶠ x in 𝓝 y, (stp a i).value x = (stp a i).value y := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hg := gap_ne (i := i) hz.mid
  obtain ⟨σ, -, h2, -, h2', δ, hδ, h4, -, -⟩ := far_loc hz hi h
  filter_upwards [far_open hz hi h, Ioo_mem_nhds (show y - δ < y by linarith) (show y < y + δ by linarith)] with x hx hxI
  obtain ⟨-, -, -, -, e, -⟩ := far_loc hz hi hx
  have h6 := (h4 x hxI).2
  have hin : ∀ v ∈ Ioo (a.port .left) (a.port .right), a.slitData.value v = arriveHeight a.k a.index (if v < a.seam then .left else .right) := fun v hv =>
    ite_eq_right (not_or.2 ⟨not_lt.2 hv.1.le, not_lt.2 hv.2.le⟩)
  rw [stp_val hg hx.fin, stp_val hg h.fin, e, h2', hin _ hx.slit, hin _ h.slit]
  have h7 : imR a i x < a.seam ↔ imR a i y < a.seam := by
    cases σ
    · rw [uIoo_of_gt hm.1] at h6 h2; exact ⟨fun _ => h2.2, fun _ => h6.2⟩
    · rw [uIoo_of_lt hm.2] at h6 h2; exact ⟨fun h => absurd h (not_lt.2 h6.1.le), fun h => absurd h (not_lt.2 h2.1.le)⟩
  simp only [h7]

/-- The far bank has no changes of the data. -/
theorem far_clean (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hi : i ≤ a.index.natAbs) (h : FarAt a i y) :
    y ∉ (N59_1Fin.clean (stp a i)).changes ∧ (N59_1Fin.clean (stp a i)).value y = (stp a i).value y := by
  have hv := stp_valid (i := i) hz hb (gap_ne hz.mid)
  have key : ∀ᶠ x in 𝓝 y, (N59_1Fin.clean (stp a i)).value x = (stp a i).value y := by
    filter_upwards [(far_val hz hi h).eventually_nhds] with x hx
    obtain ⟨z, h1, h2⟩ := ((N5_2Fin.eventually_limR hv x).and (hx.filter_mono nhdsWithin_le_nhds)).exists
    exact h1.2.symm.trans h2
  exact ⟨fun hc => N59_1Fin.clean_jump (c := (stp a i).value y) hv hc (key.filter_mono nhdsWithin_le_nhds), key.self_of_nhds⟩

end IGBlueprint.Lib.N69_2Fin
