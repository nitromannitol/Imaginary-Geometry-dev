import QuantumZipper.Proofs.GFF.K3.BubbleHardy

/-! The one-dimensional mean-zero Poincaré estimate used on rows and
columns of the mesh squares in Section 30.2. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper.K3

namespace IGBlueprint.Lib.N30_2IntervalPoincare

/-- The square of the difference of two values on a compact interval
is bounded by its length times the full derivative-square integral. -/
theorem sq_diff_le {g d : ℝ → ℝ} {a b x y : ℝ} (hd : Continuous d)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (d t) t) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (g x-g y)^2 ≤ (b-a) * ∫ t in a..b, d t ^ 2 := by
  have step (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      (g v-g u)^2 ≤ (b-a)*∫ t in a..b, d t^2 := by
    have hFTC : ∫ t in u..v, d t = g v-g u := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) (hd.intervalIntegrable _ _)
      rw [uIcc_of_le huv] at ht
      exact hg t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩
    have hcs := interval_cauchy_schwarz_sq hd huv
    rw [hFTC] at hcs
    have hmono : ∫ t in u..v, d t^2 ≤ ∫ t in a..b, d t^2 :=
      intervalIntegral.integral_mono_interval hu.1 huv hv.2
        (ae_of_all _ (fun _ => sq_nonneg _)) ((hd.pow 2).intervalIntegrable _ _)
    exact hcs.trans (mul_le_mul (by linarith [hu.1,hv.2]) hmono
      (intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)) (sub_nonneg.2 (hu.1.trans hu.2)))
  rcases le_total y x with h | h
  · exact step y x hy hx h
  · calc (g x-g y)^2 = (g y-g x)^2 := by ring
      _ ≤ _ := step x y hx hy h

/-- Deviation from the interval mean is bounded at every point by the
length times derivative-square integral. -/
theorem sq_sub_mean_le {g d : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hgC : Continuous g) (hd : Continuous d) (hg : ∀ t ∈ Icc a b, HasDerivAt g (d t) t)
    (hx : x ∈ Icc a b) :
    (g x - (∫ t in a..b, g t)/(b-a))^2 ≤ (b-a)*∫ t in a..b, d t^2 := by
  have hlen : 0 < b-a := sub_pos.2 hab
  let I := ∫ t in a..b, d t^2
  let m := (∫ t in a..b, g t)/(b-a)
  have hInt : ∫ t in a..b, g x-g t = (b-a)*(g x-m) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hgC.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul]
    dsimp [m]
    field_simp [hlen.ne']
  have hdiff : Continuous (fun t => g x-g t) := continuous_const.sub hgC
  have hCS := interval_cauchy_schwarz_sq hdiff hab.le
  rw [hInt] at hCS
  have hBD : ∫ t in a..b, (g x-g t)^2 ≤ (b-a)^2*I := by
    calc
      ∫ t in a..b, (g x-g t)^2 ≤ ∫ t in a..b, (b-a)*I :=
        intervalIntegral.integral_mono_on hab.le ((hdiff.pow 2).intervalIntegrable a b)
          intervalIntegrable_const (fun t ht => sq_diff_le hd hg hx ht)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have h1 : ((b-a)*(g x-m))^2 ≤ (b-a)^2*((b-a)*I) := by
    refine hCS.trans ?_
    calc
      (b-a)*(∫ t in a..b, (g x-g t)^2) ≤ (b-a)*((b-a)^2*I) :=
        mul_le_mul_of_nonneg_left hBD hlen.le
      _ = _ := by ring
  rw [mul_pow] at h1
  exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hlen)

/-- The integrated one-dimensional Poincaré inequality about its
ordinary Lebesgue average. -/
theorem integral_sq_sub_mean_le {g d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hgC : Continuous g) (hd : Continuous d) (hg : ∀ t ∈ Icc a b, HasDerivAt g (d t) t) :
    ∫ x in a..b, (g x - (∫ t in a..b, g t)/(b-a))^2 ≤
      (b-a)^2*∫ x in a..b, d x^2 := by
  calc ∫ x in a..b, (g x - (∫ t in a..b, g t)/(b-a))^2 ≤
      ∫ x in a..b, (b-a)*∫ t in a..b, d t^2 :=
        intervalIntegral.integral_mono_on hab.le (((hgC.sub continuous_const).pow 2).intervalIntegrable a b)
          intervalIntegrable_const (fun x hx => sq_sub_mean_le hab hgC hd hg hx)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

end IGBlueprint.Lib.N30_2IntervalPoincare
