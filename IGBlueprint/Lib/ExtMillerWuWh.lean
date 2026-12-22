import IGBlueprint.Lib.ExtMillerWuUs
import IGBlueprint.Lib.ExtMillerWuTr
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Miller–Wu, intersection dimension: boundary values are close to the inverse map at infinitely many scales
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS InteractingSLE
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- **A set covered infinitely often by a family of balls of finite weight.** -/
theorem dimH_le_io {ι : Type*} [Countable ι] {S : Set ℂ} {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (J : Set ι) (c : ι → ℂ)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hsum : ∑' i, J.indicator (fun i => ENNReal.ofReal (d i ^ a)) i ≠ ∞)
    (hS : ∀ p ∈ S, {i | i ∈ J ∧ ‖p - c i‖ ≤ K * d i}.Infinite) : dimH S ≤ ENNReal.ofReal a := by
  classical
  set f : ι → ℝ≥0∞ := J.indicator (fun i => ENNReal.ofReal (d i ^ a)) with hf
  have htail := ENNReal.tendsto_tsum_compl_atTop_zero hsum
  have hdiam : ∀ i, ediam (closedBall (c i) (K * d i)) ≤ ENNReal.ofReal (2 * K * d i) := fun i => by
    refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
    have h1 := dist_triangle_right x y (c i)
    have h2 := mem_closedBall.1 hx
    have h3 := mem_closedBall.1 hy
    linarith
  have hpow : ∀ i, ediam (closedBall (c i) (K * d i)) ^ a ≤ ENNReal.ofReal ((2 * K) ^ a) * ENNReal.ofReal (d i ^ a) := fun i => by
    refine (ENNReal.rpow_le_rpow (hdiam i) ha.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by have := hd i; positivity) ha.le, Real.mul_rpow (by positivity) (hd i),
      ENNReal.ofReal_mul (by positivity)]
  set t : Finset ι → ι → Set ℂ := fun F i => if i ∈ J ∧ i ∉ F then closedBall (c i) (K * d i) else ∅ with ht
  have hle : ∀ F i, ediam (t F i) ^ a ≤ ENNReal.ofReal ((2 * K) ^ a) * ({i | i ∉ F}.indicator f i) := fun F i => by
    by_cases h : i ∈ J ∧ i ∉ F
    · rw [ht]; simp only [h, not_false_eq_true, and_self, ite_true, indicator_of_mem, mem_ofPred_eq, hf]
      exact hpow i
    · rw [ht]; simp only [h, ite_false, ediam_empty, ENNReal.zero_rpow_of_pos ha]; exact zero_le
  have hsumF : ∀ F : Finset ι, ∑' i, ediam (t F i) ^ a ≤ ENNReal.ofReal ((2 * K) ^ a) * ∑' i : {i // i ∉ F}, f i := fun F => by
    refine (ENNReal.tsum_le_tsum (hle F)).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact (tsum_subtype {i | i ∉ F} f).symm
  have hlim : Tendsto (fun F : Finset ι => ENNReal.ofReal ((2 * K) ^ a) * ∑' i : {i // i ∉ F}, f i) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul htail (Or.inr ENNReal.ofReal_ne_top)
  have h0 : μH[a] S ≤ 0 := by
    have hr : Tendsto (fun F : Finset ι => (ENNReal.ofReal ((2 * K) ^ a) * ∑' i : {i // i ∉ F}, f i) ^ (1 / a)) atTop (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := 1 / a)).tendsto 0).comp hlim
      rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
    refine (Measure.hausdorffMeasure_le_liminf_tsum a S (l := (atTop : Filter (Finset ι)))
      (fun F => (ENNReal.ofReal ((2 * K) ^ a) * ∑' i : {i // i ∉ F}, f i) ^ (1 / a)) hr t
      (Eventually.of_forall fun F i => ?_) (Eventually.of_forall fun F p hp => ?_)).trans ?_
    · have h1 := (ENNReal.le_tsum i).trans (hsumF F)
      have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / a)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel ha.ne', ENNReal.rpow_one] at h2
    · obtain ⟨i, hi, hiF⟩ := (hS p hp).exists_notMem_finset F
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [ht]; simp only [hi.1, hiF, not_false_eq_true, and_self, ite_true]
      rw [mem_closedBall, dist_eq_norm]; exact hi.2
    · refine (liminf_le_liminf (Eventually.of_forall hsumF)).trans ?_
      exact hlim.liminf_eq.le
  have h1 : (a.toNNReal : ℝ) = a := Real.coe_toNNReal a ha.le
  have := dimH_le_of_hausdorffMeasure_ne_top (s := S) (d := a.toNNReal) (by rw [h1, le_zero_iff.1 h0]; simp)
  exact this

/-- One constant for the distortion on half discs. -/
def kK : ℝ := max 1 ((1 / 2 : ℝ) ^ (-QuantumZipper.CA.Koebe.koebeDistExp))

theorem one_le_kK : 1 ≤ kK := le_max_left _ _

variable {φ : ℂ → ℂ} {z w : ℂ}

theorem half_pow {t : ℝ} (ht : t ≤ 1 / 2) : (1 - t) ^ (-QuantumZipper.CA.Koebe.koebeDistExp) ≤ kK := by
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ 1 - t)
    (neg_nonpos.2 QuantumZipper.CA.Koebe.koebeDistExp_pos.le)).trans ?_
  exact le_max_right _ _

/-- **Distortion on the half disc.** -/
theorem half_dist (hd : DifferentiableOn ℂ φ QuantumZipper.H) (hi : InjOn φ QuantumZipper.H) (hz : z ∈ QuantumZipper.H)
    (hw : dist w z ≤ z.im / 2) : ‖deriv φ z‖ ≤ kK * ‖deriv φ w‖ ∧ ‖φ w - φ z‖ ≤ kK * (z.im * ‖deriv φ z‖) := by
  have hy : 0 < z.im := hz
  have hsub : ball z z.im ⊆ QuantumZipper.H := fun v hv => by
    have h1 := (Complex.abs_im_le_norm (v - z)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [Complex.sub_im, abs_lt] at h1
    show 0 < v.im
    linarith [h1.1]
  have hwB : w ∈ ball z z.im := mem_ball.2 (by linarith)
  have hs : dist w z / z.im ≤ 1 / 2 := by rw [div_le_iff₀ hy]; linarith
  have h1 := QuantumZipper.CA.Koebe.distortion_le_norm_deriv (hd.mono hsub) (hi.mono hsub) hwB
  have h2 := QuantumZipper.CA.Koebe.norm_sub_le_growth_global (hd.mono hsub) (hi.mono hsub) hwB
  have hp := half_pow hs
  have h0 : 0 < 1 - dist w z / z.im := by linarith
  constructor
  · rw [Real.rpow_neg h0.le] at hp
    have hq := Real.rpow_pos_of_pos h0 QuantumZipper.CA.Koebe.koebeDistExp
    have hk := one_le_kK
    calc ‖deriv φ z‖ = ((1 - dist w z / z.im) ^ QuantumZipper.CA.Koebe.koebeDistExp)⁻¹ *
          (‖deriv φ z‖ * (1 - dist w z / z.im) ^ QuantumZipper.CA.Koebe.koebeDistExp) := by
          rw [mul_left_comm, inv_mul_cancel₀ hq.ne', mul_one]
      _ ≤ kK * ‖deriv φ w‖ := mul_le_mul hp h1 (by positivity) (by linarith)
  · refine h2.trans ?_
    have := one_le_kK
    calc dist w z * (‖deriv φ z‖ * (1 - dist w z / z.im) ^ (-QuantumZipper.CA.Koebe.koebeDistExp)) ≤
          z.im * (‖deriv φ z‖ * kK) := by gcongr; linarith
      _ = _ := by ring

/-- **The recursion.** Errors that tend to zero are infinitely often controlled by the steps. -/
theorem io_control {e s : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (hs : ∀ n, 0 ≤ s n) (h0 : Tendsto e atTop (𝓝 0))
    (hstep : ∀ n, e n ≤ e (n + 1) + K * s n) : ∃ᶠ n in atTop, e n ≤ 2 * K * (((n : ℝ) + 1) ^ 2 * s n) := by
  by_contra hc
  rw [not_frequently, eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  have hN' : ∀ n, N ≤ n → 2 * K * (((n : ℝ) + 1) ^ 2 * s n) < e n := fun n hn => not_le.1 (hN n hn)
  have hpos : ∀ n, N ≤ n → 0 < e n := fun n hn => lt_of_le_of_lt (by have := hs n; positivity) (hN' n hn)
  set f : ℕ → ℝ := fun n => e n * ((n : ℝ) / (n + 1)) with hf
  have hstep' : ∀ n, N ≤ n → f n ≤ f (n + 1) := fun n hn => by
    have h1 := hstep n
    have h2 := hN' n hn
    have h3 := hpos n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set m : ℝ := (n : ℝ) + 1 with hm
    have hm0 : 0 < m := by positivity
    have h4 : e n * (2 * m ^ 2 - 1) ≤ e (n + 1) * (2 * m ^ 2) := by nlinarith
    simp only [hf]
    push_cast
    rw [← hm, show (n : ℝ) = m - 1 by rw [hm]; ring, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hm0 (by positivity)]
    have h5 : e n * (m ^ 2 - 1 / 2) ≤ e (n + 1) * m ^ 2 := by nlinarith
    nlinarith
  have hmono : ∀ n, N + 1 ≤ n → f (N + 1) ≤ f n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hstep' n (by omega))
  have hf0 : 0 < f (N + 1) := by
    have := hpos (N + 1) (by omega)
    simp only [hf]; push_cast; positivity
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa using h0.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  exact absurd (ge_of_tendsto hlim (eventually_atTop.2 ⟨N + 1, hmono⟩)) (not_le.2 hf0)

end IGBlueprint.Lib.ExtMillerWu
