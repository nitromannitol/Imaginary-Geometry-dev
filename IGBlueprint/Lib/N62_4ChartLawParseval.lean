import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Q007 §1: Parseval's identity on circles inside the unit disk

Advisor answer 007 §1: "The circular mean squares of `A_X'` are uniformly bounded over radii
below one, by Parseval. The same holds for `B''`, so Parseval and increasing radii give
`∑_n b_n² < ∞`."

* `tcoef f m = f^{(m)}(0) / m!`, the Taylor coefficients at `0`.
* `hasSum_tcoef`: a function holomorphic on the unit disk is its Taylor series there.
* `summable_norm_tcoef_mul_pow`: absolute convergence on every smaller circle.
* `hasSum_sq_tcoef`: **Parseval**, `∑ ‖tcoef f m‖² r^{2m} = circleAverage ‖f‖² 0 r` for
  `0 ≤ r < 1`. The proof uses Mathlib's polynomial Parseval on Taylor truncations and dominated
  convergence.
* `summable_sq_tcoef_of_le`: circle averages bounded uniformly in `r < 1` give
  `∑ ‖tcoef f m‖² < ∞`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real Nat
namespace IGBlueprint.Lib.N62_4ChartLaw

/-- The Taylor coefficients at `0`. -/
def tcoef (f : ℂ → ℂ) (m : ℕ) : ℂ := iteratedDeriv m f 0 / (m ! : ℂ)

/-- A function holomorphic on the unit disk is its Taylor series there. -/
theorem hasSum_tcoef {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m => tcoef f m * z ^ m) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf (mem_ball_zero_iff.2 hz)
  have he : (fun m => tcoef f m * z ^ m) =
      fun n : ℕ => ((n ! : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0 := by
    funext m
    simp only [tcoef, smul_eq_mul, sub_zero]
    ring
  rw [he]
  exact h

/-- The Taylor coefficients are the coefficients of the Cauchy power series. -/
theorem tcoef_eq_of_hasFPowerSeriesOnBall {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ENNReal} (hp : HasFPowerSeriesOnBall f p 0 R) (m : ℕ) :
    tcoef f m = p m (fun _ => 1) := by
  have h := hp.factorial_smul 1 m
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h
  rw [tcoef, ← h, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))

/-- Absolute convergence on every circle of radius `< 1`. -/
theorem summable_norm_tcoef_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) : Summable fun m => ‖tcoef f m‖ * r ^ m := by
  let R : NNReal := ⟨(r + 1) / 2, by linarith⟩
  have hRval : (R : ℝ) = (r + 1) / 2 := rfl
  have hR1 : (R : ℝ) < 1 := by rw [hRval]; linarith
  have hrR : r < R := by rw [hRval]; linarith
  have hR0 : 0 < R := by
    rw [← NNReal.coe_pos, hRval]
    linarith
  have hd : DifferentiableOn ℂ f (closedBall 0 R) := hf.mono (closedBall_subset_ball hR1)
  have hp := hd.hasFPowerSeriesOnBall hR0
  set p := cauchyPowerSeries f 0 R
  let r' : NNReal := ⟨r, hr0⟩
  have hr'val : (r' : ℝ) = r := rfl
  have hrad : (r' : ENNReal) < p.radius := by
    refine lt_of_lt_of_le ?_ hp.r_le
    exact ENNReal.coe_lt_coe.2 (by rw [← NNReal.coe_lt_coe, hr'val]; exact hrR)
  have hs := p.summable_norm_mul_pow hrad
  rw [hr'val] at hs
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
    (fun m => ?_) hs
  rw [tcoef_eq_of_hasFPowerSeriesOnBall hp m]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
  calc ‖p m (fun _ => 1)‖ ≤ ‖p m‖ * ∏ _i : Fin m, ‖(1 : ℂ)‖ := (p m).le_opNorm _
    _ = ‖p m‖ := by simp

/-- **Parseval on circles inside the unit disk.** -/
theorem hasSum_sq_tcoef {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) :
    HasSum (fun m => ‖tcoef f m‖ ^ 2 * r ^ (2 * m))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  set c : ℕ → ℂ := fun m => tcoef f m * (r : ℂ) ^ m with hc
  set P : ℕ → Polynomial ℂ := fun N => ∑ m ∈ Finset.range N, Polynomial.monomial m (c m) with hP
  have hcoeff : ∀ N i, (P N).coeff i = if i < N then c i else 0 := by
    intro N i
    simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range N) i c]
    simp only [Finset.mem_range]
  -- the partial sums of the left side are polynomial circle averages
  have hpart : ∀ N, ∑ m ∈ Finset.range N, ‖tcoef f m‖ ^ 2 * r ^ (2 * m) =
      Real.circleAverage (fun z => ‖(P N).eval z‖ ^ 2) 0 1 := by
    intro N
    rw [← Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    have hsupp : (P N).support ⊆ Finset.range N := by
      intro i hi
      rw [Polynomial.mem_support_iff, hcoeff] at hi
      rw [Finset.mem_range]
      by_contra h
      exact hi (ite_eq_right h)
    rw [Finset.sum_subset hsupp (fun i _ hi => by
      rw [Polynomial.notMem_support_iff.1 hi, norm_zero]
      norm_num)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hcoeff, ite_eq_left (Finset.mem_range.1 hm), hc]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    ring
  -- the polynomial on the unit circle is the Taylor truncation on the circle of radius `r`
  have heval : ∀ N θ, (P N).eval (circleMap 0 1 θ) =
      ∑ m ∈ Finset.range N, tcoef f m * circleMap 0 r θ ^ m := by
    intro N θ
    simp only [hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial, hc, circleMap, zero_add,
      Complex.ofReal_one, one_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow]
    ring
  set S := ∑' m, ‖tcoef f m‖ * r ^ m with hS
  have hsum := summable_norm_tcoef_mul_pow hf hr0 hr
  have hnorm : ∀ θ, ‖circleMap 0 r θ‖ = r := by
    intro θ
    rw [norm_circleMap_zero, abs_of_nonneg hr0]
  have hbound : ∀ N θ, ‖∑ m ∈ Finset.range N, tcoef f m * circleMap 0 r θ ^ m‖ ≤ S := by
    intro N θ
    calc ‖∑ m ∈ Finset.range N, tcoef f m * circleMap 0 r θ ^ m‖
        ≤ ∑ m ∈ Finset.range N, ‖tcoef f m * circleMap 0 r θ ^ m‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.range N, ‖tcoef f m‖ * r ^ m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, norm_pow, hnorm]
      _ ≤ S := hsum.sum_le_tsum _ (fun m _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
  have hS0 : 0 ≤ S := tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  -- dominated convergence on `[0, 2π]`
  have hlim : Tendsto (fun N => ∫ θ in (0 : ℝ)..2 * π,
      ‖∑ m ∈ Finset.range N, tcoef f m * circleMap 0 r θ ^ m‖ ^ 2) atTop
      (𝓝 (∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => S ^ 2)
      (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_)
      intervalIntegrable_const ?_
    · refine Continuous.aestronglyMeasurable ?_
      have : Continuous (fun θ => circleMap 0 r θ) := continuous_circleMap 0 r
      fun_prop
    · refine Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound N θ) 2
    · refine Eventually.of_forall fun θ _ => ?_
      have ht := (hasSum_tcoef hf (z := circleMap 0 r θ) (by rw [hnorm]; exact hr)).tendsto_sum_nat
      exact ((continuous_norm.pow 2).tendsto _).comp ht
  have hconv : Tendsto (fun N => ∑ m ∈ Finset.range N, ‖tcoef f m‖ ^ 2 * r ^ (2 * m)) atTop
      (𝓝 (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r)) := by
    have h2 := hlim.const_smul (2 * π)⁻¹
    simp only [hpart, Real.circleAverage_def, heval]
    exact h2
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun m => mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)) _).2 hconv

/-- **Bounded circle averages give square-summable Taylor coefficients.** -/
theorem summable_sq_tcoef_of_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {C : ℝ}
    (hC : ∀ r : ℝ, 0 ≤ r → r < 1 → Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r ≤ C) :
    Summable (fun m => ‖tcoef f m‖ ^ 2) ∧ ∑' m, ‖tcoef f m‖ ^ 2 ≤ C := by
  have hpart : ∀ N, ∑ m ∈ Finset.range N, ‖tcoef f m‖ ^ 2 ≤ C := by
    intro N
    -- the finite sum is the limit of its weighted versions as `r → 1`
    have hcont : Tendsto (fun r : ℝ => ∑ m ∈ Finset.range N, ‖tcoef f m‖ ^ 2 * r ^ (2 * m))
        (𝓝[<] 1) (𝓝 (∑ m ∈ Finset.range N, ‖tcoef f m‖ ^ 2 * 1 ^ (2 * m))) := by
      refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
      fun_prop
    simp only [one_pow, mul_one] at hcont
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hs := hasSum_sq_tcoef hf hr.1.le hr.2
    calc ∑ m ∈ Finset.range N, ‖tcoef f m‖ ^ 2 * r ^ (2 * m)
        ≤ Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r :=
          sum_le_hasSum _ (fun m _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _)) hs
      _ ≤ C := hC r hr.1.le hr.2
  have hs : Summable (fun m => ‖tcoef f m‖ ^ 2) :=
    summable_of_sum_range_le (fun m => sq_nonneg _) hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

end IGBlueprint.Lib.N62_4ChartLaw
