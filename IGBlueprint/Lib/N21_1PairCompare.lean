import IGBlueprint.Lib.N21_1PairWidth
import IGBlueprint.Lib.N20_1V

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N21_1Pair

/-- An integrable drift pointing against the signed difference contributes
no increase to its absolute value. This form also permits singular drifts
which are defined arbitrarily on a null collision set. -/
theorem abs_difference_integral_le {T : ℝ} (hT : 0 ≤ T) {D f g : ℝ → ℝ}
    (hD : Continuous D) (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (he : ∀ t ∈ Icc 0 T, D t = D 0 + ∫ u in (0 : ℝ)..t, (f u + g u))
    (hs : ∀ᵐ u ∂volume, u ∈ Icc 0 T → D u * f u ≤ 0) :
    ∀ t ∈ Icc 0 T, |D t| ≤ |D 0| + ∫ u in (0 : ℝ)..t, |g u| := by
  let E (t : ℝ) := |D 0| + ∫ u in (0 : ℝ)..t, |g u|
  have hE : ContinuousOn E (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun u => |g u|) (a := 0) (b := T)
      (by rw [← intervalIntegrable_iff']; exact hg.abs)
    rw [uIcc_of_le hT] at hp
    exact continuousOn_const.add hp
  have hE0 : E 0 = |D 0| := by simp [E]
  have hEn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ E t :=
    add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _)
  have hsub : ∀ t ∈ Icc 0 T, ∀ k : ℝ → ℝ, IntervalIntegrable k volume 0 T → IntervalIntegrable k volume 0 t :=
    fun t ht k hk => hk.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have he1 (t : ℝ) (ht : t ∈ Icc 0 T) :
      D t - E t = D 0 - E 0 + ∫ u in (0 : ℝ)..t, (f u + g u - |g u|) := by
    rw [he t ht, hE0, intervalIntegral.integral_sub (hsub t ht _ (hf.add hg)) (hsub t ht _ hg.abs)]
    unfold E
    ring
  have he2 (t : ℝ) (ht : t ∈ Icc 0 T) :
      -D t - E t = -D 0 - E 0 + ∫ u in (0 : ℝ)..t, (-(f u + g u) - |g u|) := by
    have hneg : IntervalIntegrable (fun u => -(f u + g u)) volume 0 t := (hsub t ht _ (hf.add hg)).neg
    rw [he t ht, hE0, intervalIntegral.integral_sub hneg (hsub t ht _ hg.abs),
      intervalIntegral.integral_neg]
    unfold E
    ring
  have hu := InteractingSLE.Bessel.le_of_sub_eq_integral (X := D) (Y := E)
    (f := fun u => f u + g u) (h := fun u => |g u|)
    hD.continuousOn hE (hf.add hg) hg.abs (by rw [hE0]; exact le_abs_self _) he1
    (hs.mono fun u hu hut hlt => by
      have hd : 0 < D u := (hEn u hut).trans_lt hlt
      have hf' : f u ≤ 0 := by
        by_contra h
        exact (not_lt_of_ge (hu hut)) (mul_pos hd (lt_of_not_ge h))
      linarith [le_abs_self (g u)])
  have hl := InteractingSLE.Bessel.le_of_sub_eq_integral (X := fun u => -D u) (Y := E)
    (f := fun u => -(f u + g u)) (h := fun u => |g u|)
    hD.neg.continuousOn hE (hf.add hg).neg hg.abs
    (by rw [hE0]; exact neg_le_abs _) he2
    (hs.mono fun u hu hut hlt => by
      have hd : D u < 0 := by linarith [hEn u hut]
      have hf' : 0 ≤ f u := by
        by_contra h
        exact (not_lt_of_ge (hu hut)) (mul_pos_of_neg_of_neg hd (lt_of_not_ge h))
      linarith [neg_abs_le (g u)])
  intro t ht
  exact abs_le.2 ⟨by linarith [hl t ht], hu t ht⟩

/-- On a window with one potentially singular gap, remove its singular
contribution from the other coordinates by a fixed linear change of variables.
The following estimate applies to the resulting pair of finite-variation
differences, even through admissible contacts. -/
theorem pair_window_comparison {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    {d e f g k : ℝ → ℝ} (hd : Continuous d) (he : Continuous e)
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hk : IntervalIntegrable k volume 0 T)
    (hde : ∀ t ∈ Icc 0 T, d t = d 0 + ∫ u in (0 : ℝ)..t, (f u + g u))
    (hee : ∀ t ∈ Icc 0 T, e t = e 0 + ∫ u in (0 : ℝ)..t, k u)
    (hs : ∀ᵐ u ∂volume, u ∈ Icc 0 T → d u * f u ≤ 0)
    (hLip : ∀ᵐ u ∂volume, u ∈ Icc 0 T → |g u| + |k u| ≤ L * (|d u| + |e u|)) :
    ∀ t ∈ Icc 0 T, |d t| + |e t| ≤ (|d 0| + |e 0|) * Real.exp (L * t) := by
  have hD := abs_difference_integral_le hT hd hf hg hde hs
  have hsub : ∀ t ∈ Icc 0 T, ∀ j : ℝ → ℝ, IntervalIntegrable j volume 0 T → IntervalIntegrable j volume 0 t :=
    fun t ht j hj => hj.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) : |e t| ≤ |e 0| + ∫ u in (0 : ℝ)..t, |k u| := by
    rw [hee t ht]
    have hnorm : |∫ u in (0 : ℝ)..t, k u| ≤ ∫ u in (0 : ℝ)..t, |k u| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1 (f := k)
    exact (abs_add_le _ _).trans (by linarith)
  let D (t : ℝ) := |d t| + |e t|
  have hc : Continuous D := hd.abs.add he.abs
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≤ D 0 + L * ∫ u in (0 : ℝ)..t, D u := by
    have hi : (∫ u in (0 : ℝ)..t, (|g u| + |k u|)) ≤ ∫ u in (0 : ℝ)..t, L * D u :=
      intervalIntegral.integral_mono_ae_restrict ht.1 (hsub t ht _ (hg.abs.add hk.abs))
        ((continuous_const.mul hc).intervalIntegrable _ _) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hLip] with u hu hineq
          exact hineq ⟨hu.1, hu.2.trans ht.2⟩)
    rw [intervalIntegral.integral_add (hsub t ht _ hg.abs) (hsub t ht _ hk.abs),
      intervalIntegral.integral_const_mul] at hi
    dsimp [D] at hi ⊢
    linarith [hD t ht, hE t ht]
  intro t ht
  exact N20_1V.gronwall_int hc hL ht.1 (fun u hu => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun u hu => hb u ⟨hu.1, hu.2.trans ht.2⟩)

end IGBlueprint.Lib.N21_1Pair
