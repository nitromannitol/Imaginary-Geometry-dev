import IGBlueprint.Lib.N2_2Gram
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian coordinates with a prescribed covariance

Under the law `gam` of an i.i.d. standard Gaussian sequence, the coordinates
`noise L ξ n = Σ_{k ≤ n} L n k ξ k` built from the Cholesky factor `L = chol Q` of a kernel
positive semidefinite on finite sets are a centred Gaussian family with covariance `Q`
(`integral_cexp_noise`): this is the regression construction of the printed proof ("successive
Gaussian regressions on the same countable coordinates, zero innovation at zero variance").
-/

noncomputable section

open MeasureTheory ProbabilityTheory Complex Finset

namespace IGBlueprint.Lib.N2_2Noise

open N2_2Gram

/-- The law of an i.i.d. standard Gaussian sequence. -/
def gam : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure gam := by unfold gam; infer_instance

theorem integral_cexp_gaussianReal (a : ℝ) :
    ∫ x, cexp (I * ((a * x : ℝ) : ℂ)) ∂(gaussianReal 0 1) = cexp (-((a ^ 2 : ℝ) : ℂ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) a
  rw [charFun_apply_real] at h
  have e : (fun x : ℝ => cexp (I * ((a * x : ℝ) : ℂ))) =
      fun x : ℝ => cexp ((a : ℂ) * (x : ℂ) * I) := by
    funext x; push_cast; ring_nf
  rw [e, h]
  congr 1
  push_cast
  ring

/-- The characteristic function of a finite linear combination of the Gaussian coordinates. -/
theorem integral_cexp_sum (a : ℕ → ℝ) (s : Finset ℕ) :
    ∫ ξ, cexp (I * ((∑ k ∈ s, a k * ξ k : ℝ) : ℂ)) ∂gam =
      cexp (-((∑ k ∈ s, a k ^ 2 : ℝ) : ℂ) / 2) := by
  have e : (fun ξ : ℕ → ℝ => cexp (I * ((∑ k ∈ s, a k * ξ k : ℝ) : ℂ))) =
      fun ξ => (fun y : (i : s) → ℝ => ∏ i : s, cexp (I * ((a i * y i : ℝ) : ℂ))) (s.restrict ξ) := by
    funext ξ
    simp only [Finset.restrict]
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rw [← Finset.sum_coe_sort s]
  rw [e]
  unfold gam
  rw [integral_restrict_infinitePi (X := fun _ : ℕ => ℝ) (μ := fun _ => gaussianReal 0 1) (s := s)
    (f := fun y : (i : s) → ℝ => ∏ i : s, cexp (I * ((a i * y i : ℝ) : ℂ)))]
  · rw [integral_fintype_prod_eq_prod (fun (i : s) (x : ℝ) => cexp (I * ((a i * x : ℝ) : ℂ)))]
    simp_rw [integral_cexp_gaussianReal]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_coe_sort s (fun k => -((a k : ℂ) ^ 2)), Finset.sum_neg_distrib]
  · refine (Continuous.aestronglyMeasurable ?_)
    exact continuous_finsetProd _ fun i _ => by fun_prop

/-- The regression coordinates built from a lower triangular array `L`. -/
def noise (L : ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), L n k * ξ k

theorem measurable_noise {α : Type*} [MeasurableSpace α] {L : α → ℕ → ℕ → ℝ}
    (hL : ∀ n k, Measurable fun a => L a n k) (n : ℕ) :
    Measurable fun p : α × (ℕ → ℝ) => noise (L p.1) p.2 n :=
  Finset.measurable_sum _ fun k _ =>
    ((hL n k).comp measurable_fst).mul ((measurable_pi_apply k).comp measurable_snd)

theorem sum_mul_noise_eq {L : ℕ → ℕ → ℝ} (hL : ∀ n k, n < k → L n k = 0) (u : ℕ → ℝ)
    (N : ℕ) (ξ : ℕ → ℝ) :
    ∑ n ∈ range (N + 1), u n * noise L ξ n =
      ∑ k ∈ range (N + 1), (∑ n ∈ range (N + 1), u n * L n k) * ξ k := by
  have h : ∀ n ∈ range (N + 1), noise L ξ n = ∑ k ∈ range (N + 1), L n k * ξ k := by
    intro n hn
    have hn' : n + 1 ≤ N + 1 := Finset.mem_range.1 hn
    unfold noise
    refine (Finset.sum_subset (f := fun k => L n k * ξ k) (Finset.range_subset_range.2 hn') ?_)
    intro k _ hk
    rw [hL n k (by simpa [Nat.lt_succ_iff, not_le] using hk), zero_mul]
  rw [Finset.sum_congr rfl (fun n hn => by rw [h n hn] : ∀ n ∈ range (N + 1),
    u n * noise L ξ n = u n * ∑ k ∈ range (N + 1), L n k * ξ k)]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  ring

/-- **The noise is Gaussian with covariance `Q`.** -/
theorem integral_cexp_noise {Q : ℕ → ℕ → ℝ} (hQ : ∀ F : Finset ℕ, LQGDimension.PSDOn F Q)
    (u : ℕ → ℝ) (N : ℕ) :
    ∫ ξ, cexp (I * ((∑ n ∈ range (N + 1), u n * noise (chol Q) ξ n : ℝ) : ℂ)) ∂gam =
      cexp (-((∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1), u m * u n * Q m n : ℝ) : ℂ) / 2) := by
  simp_rw [sum_mul_noise_eq (fun n k h => chol_of_gt Q h) u N]
  rw [integral_cexp_sum]
  congr 4
  have hQmn : ∀ m ∈ range (N + 1), ∀ n ∈ range (N + 1),
      Q m n = ∑ k ∈ range (N + 1), chol Q m k * chol Q n k := fun m hm n hn =>
    (sum_chol_mul_chol hQ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).symm
  rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl fun n hn => by rw [hQmn m hm n hn] :
    ∀ m ∈ range (N + 1), ∑ n ∈ range (N + 1), u m * u n * Q m n =
      ∑ n ∈ range (N + 1), u m * u n * ∑ k ∈ range (N + 1), chol Q m k * chol Q n k)]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end IGBlueprint.Lib.N2_2Noise
