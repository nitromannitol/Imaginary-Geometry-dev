import IGBlueprint.Lib.N63_3FinCOrd
import IGBlueprint.Lib.N62_7FinWrdA
import IGBlueprint.Lib.N63_6FinSwl

/-!
# Node 63.3: the real points of a copy

`vv a j x` is the point of the slit which the chart of the copy `j` gives to the real point `x`: `nmap_vv`. `wgt`: the weight of the word of the copy near
`x`, from the height of the slit at `vv a j x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos data_valid)

variable {a : Arrival} {j : ℕ}

/-- The point of the slit for the real point `x` of the copy `j`. -/
def vv (a : Arrival) (j : ℕ) (x : ℝ) : ℝ := a.port a.chosen + (if j < a.turns then a.width*x/(a.width - a.chosen.sign*x) else x)

/-- The point `x` does not go to the point at infinity. -/
def Oki (a : Arrival) (j : ℕ) (x : ℝ) : Prop := j < a.turns → a.chosen.sign*x ≠ a.width

theorem nmap_vv {x : ℝ} (hx : Oki a j x) : nmap a j (realPt x) = a.stem.hydroChart (realPt (vv a j x)) := by
  have hs := sgn_mul a.chosen
  have h0 : ∀ y : ℝ, translate (a.port a.chosen : ℂ) (realPt y) = realPt (a.port a.chosen + y) := fun y => by
    rw [N7_3Fin.translate_realPt, add_comm]
  unfold vv nmap
  show a.stem.hydroChart (translate (a.port a.chosen : ℂ) ((if j < a.turns then targetMap (-(a.chosen.sign*a.width)) else id) (realPt x))) = _
  split_ifs with hj
  · have h1 := hx hj
    have h2 : (x : ℂ) ≠ ((a.chosen.sign*a.width : ℝ) : ℂ) := fun h => h1 (by
      have h3 : x = a.chosen.sign*a.width := by exact_mod_cast h
      rw [h3, ← mul_assoc, hs, one_mul])
    have h3 : N63_6Fin.tm (a.chosen.sign*a.width) (x : ℂ) = ((a.width*x/(a.width - a.chosen.sign*x) : ℝ) : ℂ) := by
      have h4 : a.width - a.chosen.sign*x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      have h5 : a.chosen.sign*a.width - x ≠ 0 := fun h => h4 (by linear_combination a.chosen.sign * h - a.width * hs)
      have h6 : a.chosen.sign*a.width*x/(a.chosen.sign*a.width - x) = a.width*x/(a.width - a.chosen.sign*x) := by
        rw [div_eq_div_iff h5 h4]; linear_combination -(a.width*x*x) * hs
      rw [← h6]; unfold N63_6Fin.tm; push_cast; rfl
    show a.stem.hydroChart (translate _ (targetMap (-(a.chosen.sign*a.width)) (pt (x : ℂ)))) = _
    rw [N63_6Fin.target_tm h2, h3]
    exact congrArg _ (h0 _)
  · exact congrArg _ (h0 _)

/-- The number of the turns which remain at `x`. -/
def lft (a : Arrival) (j : ℕ) (x : ℝ) : ℝ := ((a.turns - j : ℕ) : ℝ) - (if j < a.turns ∧ a.width < a.chosen.sign*x then 1 else 0)

theorem data_vv {x : ℝ} (hx : Oki a j x) :
    (a.data j).value (a.chosen.sign*x) = a.chosen.sign * a.slitData.value (vv a j x) + lft a j x * period a.k := by
  have hs := sgn_mul a.chosen
  unfold vv lft Arrival.data
  by_cases hj : j < a.turns
  · have h1 := hx hj
    simp only [hj, true_and]
    show Steps.value _ (value (targetMap (-a.width) (realPt (a.chosen.sign*x)))).re - _ = _
    rw [N62_7Fin.target_real h1]
    show a.chosen.sign * a.slitData.value (a.port a.chosen + a.chosen.sign * _) + ((a.turns - j : ℕ) : ℝ) * period a.k - _ = _
    have h2 : a.chosen.sign * (a.width * (a.chosen.sign * x) / (a.width - a.chosen.sign * x)) = a.width*x/(a.width - a.chosen.sign*x) := by
      rw [mul_div_assoc']; congr 1; linear_combination (a.width*x) * hs
    rw [h2]
    split_ifs <;> ring
  · simp only [hj, false_and, ite_false]
    show a.chosen.sign * a.slitData.value (a.port a.chosen + a.chosen.sign * (a.chosen.sign*x)) + ((a.turns - j : ℕ) : ℝ) * period a.k = _
    rw [← mul_assoc, hs, one_mul, sub_zero]

theorem oki_near {x : ℝ} (hx : Oki a j x) : ∀ᶠ y in 𝓝 x, Oki a j y ∧ lft a j y = lft a j x := by
  by_cases hj : j < a.turns
  · have hc : Continuous fun y : ℝ => a.chosen.sign*y := by fun_prop
    unfold lft Oki
    simp only [hj, true_and, true_imp_iff]
    rcases lt_or_gt_of_ne (hx hj) with h | h
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
      have hy : a.chosen.sign*y < a.width := hy
      exact ⟨hy.ne, by rw [ite_eq_right (not_lt.2 hy.le), ite_eq_right (not_lt.2 h.le)]⟩
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
      have hy : a.width < a.chosen.sign*y := hy
      exact ⟨hy.ne', by rw [ite_eq_left hy, ite_eq_left h]⟩
  · refine Eventually.of_forall fun y => ⟨fun h => absurd h hj, ?_⟩
    unfold lft
    rw [ite_eq_right fun h => hj h.1, ite_eq_right fun h => hj h.1]

theorem vv_cont {x : ℝ} (hx : Oki a j x) : ContinuousAt (vv a j) x := by
  unfold vv
  refine continuousAt_const.add ?_
  by_cases hj : j < a.turns
  · simp only [ite_eq_left hj]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm (hx hj)))
  · simp only [ite_eq_right hj]; exact continuousAt_id

/-- The point of the slit increases with the point of the copy. -/
theorem vv_mono (S : Slit a.stem a.z a.x a.port a.seam) {x y : ℝ} (hx : Oki a j x) (hy : Oki a j y) (h : lft a j y = lft a j x) (hxy : x < y) :
    vv a j x < vv a j y := by
  have hs := sgn_mul a.chosen
  have hw := width_pos S
  unfold vv
  by_cases hj : j < a.turns
  · simp only [ite_eq_left hj]
    unfold lft at h
    simp only [hj, true_and] at h
    have h1 := hx hj
    have h2 := hy hj
    have h3 : 0 < (a.width - a.chosen.sign*x) * (a.width - a.chosen.sign*y) := by
      rcases lt_or_gt_of_ne h1 with g1 | g1 <;> rcases lt_or_gt_of_ne h2 with g2 | g2
      · exact mul_pos (by linarith) (by linarith)
      · rw [ite_eq_left g2, ite_eq_right (not_lt.2 g1.le)] at h; linarith
      · rw [ite_eq_right (not_lt.2 g2.le), ite_eq_left g1] at h; linarith
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have e1 : a.width - a.chosen.sign*x ≠ 0 := fun h => by rw [h, zero_mul] at h3; exact lt_irrefl _ h3
    have e2 : a.width - a.chosen.sign*y ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact lt_irrefl _ h3
    have h4 : a.width*y/(a.width - a.chosen.sign*y) - a.width*x/(a.width - a.chosen.sign*x) =
        a.width*a.width*(y - x)/((a.width - a.chosen.sign*x) * (a.width - a.chosen.sign*y)) := by
      rw [div_sub_div _ _ e2 e1]; congr 1 <;> ring
    have h5 : 0 < a.width*a.width*(y - x)/((a.width - a.chosen.sign*x) * (a.width - a.chosen.sign*y)) :=
      div_pos (mul_pos (mul_pos hw hw) (by linarith)) h3
    linarith
  · simp only [ite_eq_right hj]; linarith

/-- The cumulative weight at a point where the data are constant. -/
theorem cum_data {b : Steps} {k : ℝ} (hk : flowing k) (hv : b.valid) (q : Side) {y D : ℝ} (hy : 0 < q.sign*y) (h : ∀ᶠ z in 𝓝 y, b.value z = D) :
    (b.word k 0 0).cum q |y| = q.sign*D/lam k - 1 := by
  have hl : 0 < lam k := N62_7Fin.lam_pos hk
  cases q with
  | left =>
    simp only [Side.sign] at hy ⊢
    have h0 : y < 0 := by linarith
    have h1 := N5_2Fin.cum_left_lim (k := k) hk.1 hv 0 0 (abs_nonneg y)
    rw [zero_mul, add_zero, add_zero, abs_of_neg h0, neg_neg, N5_2Fin.limL_eq (nhdsWithin_le_nhds h)] at h1
    rw [abs_of_neg h0]
    field_simp
    linarith
  | right =>
    simp only [Side.sign] at hy ⊢
    have h0 : 0 < y := by linarith
    have h1 := N5_2Fin.cum_right_lim (k := k) hk.1 hv 0 0 (abs_nonneg y)
    rw [zero_mul, add_zero, add_zero, abs_of_pos h0, N5_2Fin.limR_eq (nhdsWithin_le_nhds h)] at h1
    rw [abs_of_pos h0]
    field_simp
    linarith

/-- The weight of the word in the direction of the launch. -/
theorem nwrd_cum (hk : flowing a.k) (hv : (a.data j).valid) (q : Side) {x D : ℝ} (hx : 0 < q.sign*x) (h : ∀ᶠ z in 𝓝 (a.chosen.sign*x), (a.data j).value z = D) :
    (nwrd a j).cum q |x| = q.sign*a.chosen.sign*D/lam a.k - 1 := by
  unfold nwrd
  cases hc : a.chosen with
  | right =>
    rw [hc] at h
    simp only [Side.sign, one_mul, mul_one] at h ⊢
    exact cum_data hk hv q hx h
  | left =>
    rw [hc] at h
    show (a.word j).swap.cum q |x| = _
    rw [N5_4.cum_swap]
    have h1 : |x| = |Side.left.sign*x| := by simp [Side.sign]
    rw [h1]
    refine (cum_data hk hv q.opp (by cases q <;> simp [Side.sign, Side.opp] at hx ⊢ <;> linarith) h).trans ?_
    cases q <;> simp [Side.sign, Side.opp]

/-- **The weight near a real point of a copy**, from the height of the slit. -/
theorem wgt (hk : flowing a.k) (hb : a.b.valid) (S : Slit a.stem a.z a.x a.port a.seam) (q : Side) {x D : ℝ} (hx : Oki a j x) (hq : 0 < q.sign*x)
    (hD : ∀ᶠ v in 𝓝 (vv a j x), a.slitData.value v = D) :
    ∀ᶠ y in 𝓝 x, 0 < q.sign*y ∧ (nwrd a j).cum q |y| = (q.sign*D + q.sign*a.chosen.sign*lft a j x*period a.k)/lam a.k - 1 := by
  have hs := sgn_mul a.chosen
  have h0 : ∀ᶠ y in 𝓝 x, (a.data j).value (a.chosen.sign*y) = a.chosen.sign*D + lft a j x*period a.k := by
    filter_upwards [oki_near hx, (vv_cont hx).tendsto.eventually hD] with y ⟨h1, h2⟩ h3
    rw [data_vv h1, h3, h2]
  have hc : Continuous fun y : ℝ => a.chosen.sign*y := by fun_prop
  have hp : ∀ᶠ y in 𝓝 x, 0 < q.sign*y := (isOpen_lt continuous_const (by fun_prop : Continuous fun y : ℝ => q.sign*y)).mem_nhds hq
  filter_upwards [eventually_eventually_nhds.2 h0, hp] with y h1 h2
  refine ⟨h2, ?_⟩
  rw [nwrd_cum hk (data_valid S hb j) q h2 (D := a.chosen.sign*D + lft a j x*period a.k) ?_]
  · congr 2; linear_combination (q.sign*D) * hs
  · have h3 : Tendsto (fun z : ℝ => a.chosen.sign*z) (𝓝 (a.chosen.sign*y)) (𝓝 y) := by
      have := hc.tendsto (a.chosen.sign*y)
      rwa [← mul_assoc, hs, one_mul] at this
    filter_upwards [h3.eventually h1] with z hz
    rwa [← mul_assoc, hs, one_mul] at hz

end IGBlueprint.Lib.N63_3Fin
