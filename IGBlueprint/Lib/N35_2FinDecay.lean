import IGBlueprint.Lib.N35_2FinPow

/-!
# Node 35.2: decay of the distances at the rate of the inverse square of the gap
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The clock density `1/X²`, with `X` cut below at `η`. -/
def rt (η : ℝ) (X : Angle) (u : ℝ) : ℝ := 1 / max η (X u.toNNReal) ^ 2

theorem continuous_rt {η : ℝ} (hη : 0 < η) {X : Angle} (hX : Continuous X) :
    Continuous (rt η X) := by
  refine continuous_const.div (((continuous_const.max (hX.comp continuous_real_toNNReal))).pow 2)
    fun u => ?_
  have := hη.trans_le (le_max_left η (X u.toNNReal))
  positivity

theorem rt_nonneg (η : ℝ) (X : Angle) (u : ℝ) : 0 ≤ rt η X u := by unfold rt; positivity

theorem rt_eq {η : ℝ} {X : Angle} {u : ℝ} (h : η ≤ X u.toNNReal) :
    rt η X u = 1 / X u.toNNReal ^ 2 := by unfold rt; rw [max_eq_right h]

variable {η : ℝ} {X Z : Angle}

theorem hasDerivAt_clock {k : ℝ → ℝ} (hk : Continuous k) (c b t : ℝ) :
    HasDerivAt (fun t => c * Real.exp (-(b * ∫ u in (0 : ℝ)..t, k u)))
      (-(b * (c * Real.exp (-(b * ∫ u in (0 : ℝ)..t, k u)) * k t))) t := by
  have h1 := hk.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  exact (((h1.const_mul b).neg.exp).const_mul c).congr_deriv (by
    show c * (Real.exp (-(b * ∫ u in (0 : ℝ)..t, k u)) * -(b * k t)) = _
    ring)

/-- **Decay at a general rate.** -/
theorem decay_gen {k : ℝ → ℝ} (hk : Continuous k) (hk0 : ∀ u, 0 ≤ k u) (hX : Continuous X)
    (hZ : Continuous Z) (hnX : ∀ t, noCollisionTime X t) (hnZ : ∀ t, noCollisionTime Z t) {T : ℝ≥0}
    (hr : ∀ u : ℝ≥0, u ≤ T → Z u ∈ Ioo 0 (2 * π) →
      (X u - Z u) * k u ≤ Real.cot (Z u / 2) - Real.cot (X u / 2))
    (h : ∀ t ≤ T, X t - Z t = X 0 - Z 0 + (cotInt X t - cotInt Z t)) :
    ∀ t ≤ T, X t - Z t ≤ (X 0 - Z 0) * Real.exp (-(1 * ∫ u in (0 : ℝ)..t, k u)) := by
  intro t ht
  set H : ℝ → ℝ := fun t => (X 0 - Z 0) * Real.exp (-(1 * ∫ u in (0 : ℝ)..t, k u)) with hH
  have hH' : ∀ t, HasDerivAt H (-(1 * (H t * k t))) t := fun t => hasDerivAt_clock hk _ 1 t
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hH' t).continuousAt
  by_contra hc
  push Not at hc
  let S : Set ℝ≥0 := {u | u ≤ t ∧ X u - Z u ≤ H u}
  have hS0 : (0 : ℝ≥0) ∈ S := ⟨zero_le, by simp [hH]⟩
  have hScl : IsClosed S := isClosed_Iic.inter
    (isClosed_le (hX.sub hZ) (hHc.comp NNReal.continuous_coe))
  have hSb : BddAbove S := ⟨t, fun u hu => hu.1⟩
  have hs : sSup S ∈ S := hScl.csSup_mem ⟨0, hS0⟩ hSb
  set s := sSup S
  have hbet : ∀ u, s < u → u ≤ t → H u ≤ X u - Z u := by
    intro u hsu hut
    by_contra hcu
    push Not at hcu
    exact absurd (le_csSup hSb ⟨hut, hcu.le⟩) (not_le.2 hsu)
  have hst : (s : ℝ) ≤ t := hs.1
  have e1 := h t ht
  have e2 := h s (hs.1.trans ht)
  have c1 := cotInt_sub hX hnX (s := s) (t := t)
  have c2 := cotInt_sub hZ hnZ (s := s) (t := t)
  have hii : ∀ {Z : Angle}, Continuous Z → (∀ t, noCollisionTime Z t) →
      IntervalIntegrable (fun u : ℝ => Real.cot (Z u.toNNReal / 2)) volume s t := fun hZ hn =>
    (GapContraction.intervalIntegrable_cot hZ (hn s)).symm.trans
      (GapContraction.intervalIntegrable_cot hZ (hn t))
  have hcont : Continuous fun u => -(1 * (H u * k u)) := ((hHc.mul hk).const_smul (1 : ℝ)).neg
  have hHst : ∫ u in (s : ℝ)..t, -(1 * (H u * k u)) = H t - H s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hH' u)
      (hcont.intervalIntegrable _ _)
  have hsub : Ioc (s : ℝ) t ⊆ Icc 0 t := fun u hu => ⟨s.2.trans hu.1.le, hu.2⟩
  have hle : ∫ u in (s : ℝ)..t, (Real.cot (X u.toNNReal / 2) - Real.cot (Z u.toNNReal / 2)) ≤
      ∫ u in (s : ℝ)..t, -(1 * (H u * k u)) := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
    refine integral_mono_ae (((hii hX hnX).sub (hii hZ hnZ)).1)
      ((hcont.intervalIntegrable _ _).1) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hnZ t).1,
      ae_restrict_mem measurableSet_Ioc] with u hu1 hu
    have hu0 : 0 ≤ u := s.2.trans hu.1.le
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have k1 := hr _ (hut.trans ht) hu1
    have k2 := hbet _ ((Real.lt_toNNReal_iff_coe_lt).2 hu.1) hut
    rw [Real.coe_toNNReal _ hu0] at k1 k2
    have k3 := mul_le_mul_of_nonneg_right k2 (hk0 u)
    show _ ≤ -(1 * (H u * k u))
    linarith
  rw [intervalIntegral.integral_sub (hii hX hnX) (hii hZ hnZ), ← c1, ← c2, hHst] at hle
  have := hs.2
  have hc' : H t < X t - Z t := hc
  linarith

/-- **Decay at rate `1/X²`.** -/
theorem decay_sq (hη : 0 < η) (hX : Continuous X) (hZ : Continuous Z)
    (hnX : ∀ t, noCollisionTime X t) (hnZ : ∀ t, noCollisionTime Z t) (hZX : ∀ t, Z t ≤ X t)
    {T : ℝ≥0} (hr : ∀ t ≤ T, X t ∈ Icc η π)
    (h : ∀ t ≤ T, X t - Z t = X 0 - Z 0 + (cotInt X t - cotInt Z t)) :
    ∀ t ≤ T, X t - Z t ≤ (X 0 - Z 0) * Real.exp (-(1 * ∫ u in (0 : ℝ)..t, rt η X u)) := by
  refine decay_gen (continuous_rt hη hX) (rt_nonneg η X) hX hZ hnX hnZ (fun u hu hz => ?_) h
  have hXu := hr u hu
  rw [rt_eq (by rw [Real.toNNReal_coe]; exact hXu.1), Real.toNNReal_coe, mul_one_div]
  exact cot_sub_ge hz.1 (hZX u) hXu.2

/-- **The integrated power.** -/
theorem int_pow_le (hη : 0 < η) (hX : Continuous X) (hZ : Continuous Z)
    (hnX : ∀ t, noCollisionTime X t) (hnZ : ∀ t, noCollisionTime Z t) (hZX : ∀ t, Z t ≤ X t)
    {T : ℝ≥0} (hr : ∀ t ≤ T, X t ∈ Icc η π)
    (h : ∀ t ≤ T, X t - Z t = X 0 - Z 0 + (cotInt X t - cotInt Z t)) {β : ℝ} (hβ : 0 < β) :
    ∫ u in (0 : ℝ)..T, (X u.toNNReal - Z u.toNNReal) ^ β * rt η X u ≤ (X 0 - Z 0) ^ β / β := by
  have hd := decay_sq hη hX hZ hnX hnZ hZX hr h
  have hD0 : 0 ≤ X 0 - Z 0 := by linarith [hZX 0]
  set c := (X 0 - Z 0) ^ β with hcdef
  have hc : 0 ≤ c := Real.rpow_nonneg hD0 _
  set H : ℝ → ℝ := fun t => c * Real.exp (-(β * ∫ u in (0 : ℝ)..t, rt η X u)) with hH
  have hH' : ∀ t, HasDerivAt H (-(β * (H t * rt η X t))) t := fun t => hasDerivAt_clock (continuous_rt hη hX) c β t
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hH' t).continuousAt
  have hcont : Continuous fun u => H u * rt η X u := hHc.mul (continuous_rt hη hX)
  have hint : ∫ u in (0 : ℝ)..T, -(β * (H u * rt η X u)) = H T - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hH' u)
      ((hcont.const_smul β).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hint
  have hH0 : H 0 = c := by simp [hH]
  have hHT : 0 ≤ H T := mul_nonneg hc (Real.exp_pos _).le
  have h1 : ∫ u in (0 : ℝ)..T, (X u.toNNReal - Z u.toNNReal) ^ β * rt η X u ≤
      ∫ u in (0 : ℝ)..T, H u * rt η X u := by
    refine intervalIntegral.integral_mono_on T.coe_nonneg ?_ (hcont.intervalIntegrable _ _)
      fun u hu => ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact ((((hX.comp continuous_real_toNNReal).sub (hZ.comp continuous_real_toNNReal))).rpow_const
        fun _ => .inr hβ.le).mul (continuous_rt hη hX)
    · refine mul_le_mul_of_nonneg_right ?_ (rt_nonneg _ _ _)
      have hut : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hdu := hd _ hut
      rw [Real.coe_toNNReal _ hu.1] at hdu
      calc (X u.toNNReal - Z u.toNNReal) ^ β
          ≤ ((X 0 - Z 0) * Real.exp (-(1 * ∫ v in (0 : ℝ)..u, rt η X v))) ^ β :=
            Real.rpow_le_rpow (by linarith [hZX u.toNNReal]) hdu hβ.le
        _ = H u := by
            rw [Real.mul_rpow hD0 (Real.exp_pos _).le, ← Real.exp_mul]
            simp only [hH, hcdef]
            congr 2
            ring
  refine h1.trans ?_
  rw [le_div_iff₀ hβ]
  linarith

end IGBlueprint.Lib.N35_2Fin
