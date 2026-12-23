import IGBlueprint.Lib.N62_7FinWrdA
import IGBlueprint.Lib.N62_7FinClo
import IGBlueprint.Lib.N62_6FinDefs
import IGBlueprint.Lib.N8_4FinRem
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 62.6, `CopiesStep`: the weights at the joints

For a landing which is not at a change of the data: the first cumulative and the total weight of the words of the chords on the genuine side, and on the side of the
near and the far bank. With them the numbers in the clauses of `throughCopies`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N62_6Fin.QC

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin

variable {a : Arrival}

/-- Outside the slit, near a corner, the data are the data at the landing point. -/
theorem outer_value (S : Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (e : Side) :
    ∀ᶠ t in 𝓝 (a.port e), (t < a.corners.1 ∨ a.corners.2 < t) → a.slitData.value t = a.c := by
  have h1 : (value (a.stem.hydroChart (realPt (a.port e)))).re = a.x := by
    rw [(S.corner (a.port e)).2 (by cases e; exacts [Or.inl rfl, Or.inr rfl])]; exact Complex.ofReal_re _
  have h2 := (re_cont S).tendsto (a.port e)
  rw [h1] at h2
  filter_upwards [h2.eventually (hb _ hx)] with t ht hout
  show (if t < a.corners.1 ∨ a.corners.2 < t then _ else _) = _
  rw [ite_eq_left hout]
  show a.b.value _ + _ = a.b.value _ + _
  rw [ht]

/-- The data of the chord `j` before the change of target, outside the slit. -/
theorem out_near (S : Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (u : ℝ) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), ((a.viewedData a.chosen).withHeight u).value t = a.chosen.sign*a.c + u) ∧
    ∀ᶠ t in 𝓝[<] (-a.width), ((a.viewedData a.chosen).withHeight u).value t = a.chosen.sign*a.c + u := by
  have hv : ∀ x, ((a.viewedData a.chosen).withHeight u).value x = a.chosen.sign * a.slitData.value (a.port a.chosen + a.chosen.sign * x) + u := fun _ => rfl
  have hc : Continuous fun x : ℝ => a.port a.chosen + a.chosen.sign * x := by fun_prop
  have hw : a.width = a.corners.2 - a.corners.1 := rfl
  constructor
  · have h1 := hc.tendsto 0
    rw [mul_zero, add_zero] at h1
    filter_upwards [nhdsWithin_le_nhds (h1.eventually (outer_value S hb hx a.chosen)), self_mem_nhdsWithin] with t h2 h3
    have h3 : 0 < t := h3
    rw [hv, h2]
    cases h : a.chosen
    · left; show a.corners.1 + (-1:ℝ) * t < a.corners.1; linarith
    · right; show a.corners.2 < a.corners.2 + (1:ℝ) * t; linarith
  · have h1 := hc.tendsto (-a.width)
    have e1 : a.port a.chosen + a.chosen.sign * -a.width = a.port a.chosen.opp := by
      cases a.chosen
      · show a.corners.1 + (-1:ℝ) * -a.width = a.corners.2; rw [hw]; ring
      · show a.corners.2 + (1:ℝ) * -a.width = a.corners.1; rw [hw]; ring
    rw [e1] at h1
    filter_upwards [nhdsWithin_le_nhds (h1.eventually (outer_value S hb hx a.chosen.opp)), self_mem_nhdsWithin] with t h2 h3
    have h3 : t < -a.width := h3
    rw [hv, h2]
    cases h : a.chosen
    · right; show a.corners.2 < a.corners.1 + (-1:ℝ) * t; linarith
    · left; show a.corners.2 + (1:ℝ) * t < a.corners.1; linarith

/-- The shift of the chosen corner. -/
theorem shift_eq (a : Arrival) : a.chosen.sign * a.cornerShift a.chosen = a.turns * period a.k := by
  by_cases hi : a.index ≤ 0
  · have hc : a.chosen = .right := ite_eq_left hi
    have ht : (a.turns : ℝ) = -(a.index : ℝ) := by
      have h1 : a.turns = (-a.index).toNat := ite_eq_left hi
      have h2 : (a.turns : ℤ) = -a.index := by rw [h1]; exact Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2
    rw [hc, ht]
    show (1:ℝ) * (-(1:ℝ) * lam a.k - (-lam a.k + a.index * period a.k)) = _
    ring
  · have hc : a.chosen = .left := ite_eq_right hi
    have ht : (a.turns : ℝ) = (a.index : ℝ) - 1 := by
      have h1 : a.turns = (a.index-1).toNat := ite_eq_right hi
      have h2 : (a.turns : ℤ) = a.index - 1 := by rw [h1]; exact Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2
    rw [hc, ht]
    show (-1:ℝ) * (-(-1:ℝ) * lam a.k - (lam a.k - period a.k + a.index * period a.k)) = _
    ring

theorem tilt_cast {j : ℕ} (hj : j ≤ a.turns) : a.tilt j = (a.turns : ℝ) * period a.k - j * period a.k := by
  show ((a.turns - j : ℕ) : ℝ) * period a.k = _
  rw [Nat.cast_sub hj]; ring

theorem weight_eq {j : ℕ} (hj : j ≤ a.turns) : a.forwardWeight a.chosen - j * period a.k / lam a.k = (a.chosen.sign * a.c + a.tilt j) / lam a.k - 1 := by
  show a.chosen.sign * (a.c + a.cornerShift a.chosen) / lam a.k - 1 - _ = _
  rw [mul_add, shift_eq, tilt_cast hj]; ring

section Words

variable (S : Slit a.stem a.z a.x a.port a.seam) (hk : flowing a.k) (hb : a.b.valid) (hx : a.x ∉ a.b.changes)
include S hk hb hx

theorem right_of {j : ℕ} {r c : ℝ} (hr : 0 ≤ r) (h : ∀ᶠ t in 𝓝[>] r, (a.data j).value t = c) : (a.word j).cum .right r = c / lam a.k - 1 := by
  have h1 := N5_2Fin.cum_right_lim (k := a.k) hk.1 (data_valid S hb j) 0 0 hr
  rw [zero_mul, add_zero, add_zero, N5_2Fin.limR_eq h] at h1
  have hl := lam_pos hk
  have h2 : lam a.k * (1 + (a.word j).cum .right r) = c := h1
  rw [← h2, mul_div_cancel_left₀ _ hl.ne']; ring

theorem right_zero {j : ℕ} (hj : j ≤ a.turns) : (a.word j).cum .right 0 = a.forwardWeight a.chosen - j * period a.k / lam a.k := by
  rw [weight_eq hj]
  have hw := width_pos S
  obtain ⟨h1, -⟩ := out_near S hb hx (a.tilt j)
  refine right_of S hk hb hx le_rfl ?_
  by_cases ht : j < a.turns
  · have hd : a.data j = Arrival.intermediate a.k a.width ((a.viewedData a.chosen).withHeight (a.tilt j)) := ite_eq_left ht
    have h2 : Tendsto (fun t : ℝ => a.width * t / (a.width - t)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : ContinuousAt (fun t : ℝ => a.width * t / (a.width - t)) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [sub_zero]; exact hw.ne')
        have h4 := h3.tendsto
        simp only [mul_zero, zero_div] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hw)] with t h3 h4 using div_pos (mul_pos hw h3) (sub_pos.2 h4)
    filter_upwards [h2.eventually h1, nhdsWithin_le_nhds (gt_mem_nhds hw)] with t h3 h4
    rw [hd]
    show Steps.value _ (value (targetMap (-a.width) (realPt t))).re - (if a.width < t then _ else _) = _
    rw [target_real h4.ne, ite_eq_right (not_lt.2 h4.le), sub_zero]; exact h3
  · have hd : a.data j = (a.viewedData a.chosen).withHeight (a.tilt j) := ite_eq_right ht
    rw [hd]; exact h1

theorem right_total {j : ℕ} (hj : j < a.turns) : (a.word j).total .right = a.forwardWeight a.chosen - (j+1 : ℕ) * period a.k / lam a.k := by
  rw [weight_eq hj]
  have hw := width_pos S
  obtain ⟨-, h1⟩ := out_near S hb hx (a.tilt j)
  have hd : a.data j = Arrival.intermediate a.k a.width ((a.viewedData a.chosen).withHeight (a.tilt j)) := ite_eq_left hj
  have h2 : Tendsto (fun t : ℝ => a.width * t / (a.width - t)) atTop (𝓝[<] (-a.width)) := by
    have e : ∀ t : ℝ, a.width < t → a.width * t / (a.width - t) = -a.width - a.width * a.width / (t - a.width) := fun t ht => by
      have h3 : a.width - t ≠ 0 := (by linarith : a.width - t < 0).ne
      have h4 : t - a.width ≠ 0 := (by linarith : 0 < t - a.width).ne'
      field_simp; ring
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto (fun t : ℝ => -a.width - a.width * a.width / (t - a.width)) atTop (𝓝 (-a.width - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-a.width) tendsto_id))
      rw [sub_zero] at h3
      exact h3.congr' (by filter_upwards [eventually_gt_atTop a.width] with t ht using (e t ht).symm)
    · filter_upwards [eventually_gt_atTop a.width] with t ht
      rw [e t ht]
      have : 0 < a.width * a.width / (t - a.width) := div_pos (mul_pos hw hw) (sub_pos.2 ht)
      show -a.width - a.width * a.width / (t - a.width) < -a.width; linarith
  have h5 : ∀ᶠ t in atTop, (a.data j).value t = a.chosen.sign*a.c + a.tilt (j+1) := by
    filter_upwards [h2.eventually h1, eventually_gt_atTop a.width] with t h3 h4
    rw [hd]
    show Steps.value _ (value (targetMap (-a.width) (realPt t))).re - (if a.width < t then _ else _) = _
    rw [target_real h4.ne', ite_eq_left h4, h3, tilt_cast hj.le, tilt_cast hj]; push_cast; ring
  obtain ⟨R, h6⟩ := eventually_atTop.1 h5
  obtain ⟨R', h7⟩ := eventually_atTop.1 (N8_4Fin.cum_total (a.word j) .right)
  set r := max (max R R') 0
  rw [← h7 r ((le_max_right _ _).trans (le_max_left _ _))]
  refine right_of S hk hb hx (le_max_right _ _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h6 t (((le_max_left _ _).trans (le_max_left _ _)).trans (le_of_lt ht))

omit hx in
theorem left_zero {j : ℕ} (hj : j ≤ a.turns) : (a.word j).cum .left 0 = j * period a.k / lam a.k := by
  obtain ⟨h1, -⟩ := wordStep a hk hb S j hj
  obtain ⟨v, h2, h3⟩ := ((N42_1Fin.cum_right (a.word j) .left 0).and (Ioo_mem_nhdsGT (nearLen_pos S j))).exists
  rw [← h2]; exact h1 v h3

omit hx in
theorem left_total {j : ℕ} (hj : j < a.turns) : (a.word j).total .left = (j+1 : ℕ) * period a.k / lam a.k - 2 := by
  obtain ⟨-, h1⟩ := wordStep a hk hb S j hj.le
  have hw := width_pos S
  obtain ⟨n1, n2⟩ := nearEnd_mem S
  obtain ⟨R, h7⟩ := eventually_atTop.1 (N8_4Fin.cum_total (a.word j) .left)
  set L := a.width * (-nearEnd a) / (nearEnd a + a.width)
  have hN0 : 0 < nearEnd a + a.width := by linarith
  have hL : 0 < L := div_pos (mul_pos hw (by linarith)) hN0
  -- a point of the far bank with a large image
  set m := max R L + 1
  have hm : 0 < m := by have := le_max_right R L; linarith
  have hmL : L < m := by have := le_max_right R L; linarith
  have hs : 0 < a.width + m := by linarith
  set x := -(a.width * m / (a.width + m))
  have e1 : x + a.width = a.width * a.width / (a.width + m) := by show -(a.width * m / (a.width + m)) + a.width = _; field_simp; ring
  have hx1 : 0 < x + a.width := by rw [e1]; positivity
  have e2 : a.width * x / (x + a.width) = -m := by rw [e1]; show a.width * -(a.width * m / (a.width + m)) / _ = _; field_simp
  have hx2 : x < nearEnd a := by
    have h2 : L < m := hmL
    rw [div_lt_iff₀ hN0] at h2
    show -(a.width * m / (a.width + m)) < _
    rw [neg_lt, lt_div_iff₀ hs]; nlinarith
  have h3 := h1 x ⟨by linarith, hx2⟩
  rw [ite_eq_left hj, e2, abs_neg, abs_of_pos hm, h7 m (by have := le_max_left R L; linarith)] at h3
  rw [h3]; push_cast; ring

end Words

/-! ### The numbers in the clauses -/

/-- The period in units of `lam`. -/
theorem period_lam {k : ℝ} (hk : flowing k) : period k / lam k = 4 - k := by
  have h1 := lam_pos hk
  have h2 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h3 := Real.mul_self_sqrt hk.1.le
  rw [div_eq_iff h1.ne', N43_3Fin.period_dual k hk.1]

theorem weight_lt (hk : flowing a.k) (hj : a.jumpLaw) (j : ℕ) : a.forwardWeight a.chosen - j * period a.k / lam a.k < avoid a.k := by
  have h1 := (hj.2.2.1 a.chosen).2
  have hl := lam_pos hk
  have h2 : a.jump a.chosen / lam a.k < 2 - (4 - a.k)/2 := by
    rw [← period_lam hk, div_lt_iff₀ hl]
    refine h1.trans_le (le_of_eq ?_)
    field_simp
  have h3 : 0 ≤ (j : ℝ) * period a.k / lam a.k := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (period_nonneg hk)) hl.le
  rw [hj.2.2.2.2 a.chosen]
  unfold avoid; linarith

end IGBlueprint.Lib.N62_6Fin.QC
