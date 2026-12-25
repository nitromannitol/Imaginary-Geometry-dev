import QuantumZipper.Proofs.Probability.CameronMartin
import Mathlib

/-!
# A1b, part B: truncated two point functions of Gaussian exponentials

`wick Y P i = exp (Y i - Var/2)`; `cut a x = min 1 e^{-(x-a)/2}` is the truncation (it changes only by a bounded factor under a
bounded shift). By Cameron-Martin `E[wick i · wick j · cut (Y l) · cut (Y m)]` is explicit; it changes little when `i` is replaced by
`i'` with almost the same covariances.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal

namespace MoT.S03A1B

/-! ## The truncation -/

def cut (a x : ℝ) : ℝ := min 1 (Real.exp (-(x - a) / 2))

theorem cut_nonneg (a x : ℝ) : 0 ≤ cut a x := le_min zero_le_one (Real.exp_pos _).le
theorem cut_le_one (a x : ℝ) : cut a x ≤ 1 := min_le_left _ _
theorem continuous_cut (a : ℝ) : Continuous (cut a) := by unfold cut; fun_prop

theorem cut_shift {a x y e : ℝ} (h : |x - y| ≤ e) : cut a x ≤ Real.exp (e / 2) * cut a y := by
  have he : 0 ≤ e := (abs_nonneg _).trans h
  unfold cut
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  refine min_le_min (Real.one_le_exp (by linarith)) (Real.exp_le_exp.2 ?_)
  linarith [(abs_le.1 h).1]

theorem cut_le {a x θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : cut a x ≤ Real.exp (-θ * (x - a)) := by
  rcases le_total x a with h | h
  · exact (min_le_left _ _).trans (Real.one_le_exp (by nlinarith))
  · refine (min_le_right _ _).trans (Real.exp_le_exp.2 ?_)
    nlinarith

theorem one_sub_cut {a x κ : ℝ} (hκ : 0 ≤ κ) : 1 - cut a x ≤ Real.exp (κ * (x - a)) := by
  rcases le_total x a with h | h
  · have : cut a x = 1 := min_eq_left (Real.one_le_exp (by linarith))
    rw [this, sub_self]; exact (Real.exp_pos _).le
  · have := cut_nonneg a x
    have := Real.one_le_exp (mul_nonneg hκ (sub_nonneg.2 h))
    linarith

/-! ## Gaussian identities -/

variable {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : I → Ω → ℝ}

/-- The normalized exponential. -/
def wick (Y : I → Ω → ℝ) (P : Measure Ω) (i : I) (ω : Ω) : ℝ := Real.exp (Y i ω - covK Y P i i / 2)

theorem wick_pos (i : I) (ω : Ω) : 0 < wick Y P i ω := Real.exp_pos _

theorem covK_comm (i j : I) : covK Y P i j = covK Y P j i := covariance_comm _ _

theorem comb_eq (σ : I →₀ ℝ) (ω : Ω) : comb Y σ ω = σ.sum fun i r => r * Y i ω := rfl
theorem covShift_eq (σ : I →₀ ℝ) (j : I) : covShift Y P σ j = σ.sum fun i r => r * covK Y P j i := rfl
theorem covNorm_eq (σ : I →₀ ℝ) : covNorm Y P σ = σ.sum fun j r => r * covShift Y P σ j := rfl

/-- `x · δ_i + y · δ_j`. -/
def two (i j : I) (x y : ℝ) : I →₀ ℝ := Finsupp.single i x + Finsupp.single j y

theorem two_sum (i j : I) (x y : ℝ) (g : I → ℝ) : (two i j x y).sum (fun i r => r * g i) = x * g i + y * g j := by
  unfold two
  rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

theorem comb_two (i j : I) (x y : ℝ) (ω : Ω) : comb Y (two i j x y) ω = x * Y i ω + y * Y j ω := by
  rw [comb_eq]; exact two_sum i j x y fun i => Y i ω

theorem shift_two (i j l : I) (x y : ℝ) : covShift Y P (two i j x y) l = x * covK Y P l i + y * covK Y P l j := by
  rw [covShift_eq]; exact two_sum i j x y fun i => covK Y P l i

theorem norm_two (i j : I) (x y : ℝ) : covNorm Y P (two i j x y) =
    x ^ 2 * covK Y P i i + 2 * x * y * covK Y P i j + y ^ 2 * covK Y P j j := by
  rw [covNorm_eq]
  refine (two_sum i j x y fun l => covShift Y P (two i j x y) l).trans ?_
  rw [shift_two, shift_two, covK_comm j i]; ring

section Gauss
variable (hX : IsGaussianProcess Y P) (hm : ∀ i, Measurable (Y i)) (hc : ∀ i, P[Y i] = 0)
include hX hm hc

theorem integral_exp_two (i j : I) (x y : ℝ) :
    Integrable (fun ω => Real.exp (x * Y i ω + y * Y j ω)) P ∧ ∫ ω, Real.exp (x * Y i ω + y * Y j ω) ∂P =
      Real.exp ((x ^ 2 * covK Y P i i + 2 * x * y * covK Y P i j + y ^ 2 * covK Y P j j) / 2) := by
  obtain ⟨h1, h2⟩ := tiltDensity_integral hX hm hc (two i j x y)
  set N := covNorm Y P (two i j x y) with hN
  have e : ∀ ω, Real.exp (x * Y i ω + y * Y j ω) = Real.exp (N / 2) * tiltDensity Y P (two i j x y) ω := fun ω => by
    unfold tiltDensity; rw [comb_two, ← Real.exp_add]; congr 1; ring
  simp only [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2, mul_one, hN, norm_two]

theorem wick_mul (i j : I) (ω : Ω) :
    wick Y P i ω * wick Y P j ω = Real.exp (covK Y P i j) * tiltDensity Y P (two i j 1 1) ω := by
  unfold wick tiltDensity
  rw [comb_two, norm_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem integrable_wick_mul (i j : I) : Integrable (fun ω => wick Y P i ω * wick Y P j ω) P := by
  simp only [wick_mul hX hm hc]
  exact (tiltDensity_integral hX hm hc _).1.const_mul _

theorem integral_wick_mul (i j : I) : ∫ ω, wick Y P i ω * wick Y P j ω ∂P = Real.exp (covK Y P i j) := by
  simp only [wick_mul hX hm hc]
  rw [integral_const_mul, (tiltDensity_integral hX hm hc _).2, mul_one]

theorem integral_wick (i : I) : Integrable (wick Y P i) P ∧ ∫ ω, wick Y P i ω ∂P = 1 := by
  obtain ⟨h1, h2⟩ := integral_exp_two hX hm hc i i 1 0
  have e : ∀ ω, wick Y P i ω = Real.exp (-(covK Y P i i / 2)) * Real.exp (1 * Y i ω + 0 * Y i ω) := fun ω => by
    unfold wick; rw [← Real.exp_add]; congr 1; ring
  have e' : wick Y P i = fun ω => Real.exp (-(covK Y P i i / 2)) * Real.exp (1 * Y i ω + 0 * Y i ω) := funext e
  rw [e']
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2, ← Real.exp_add, Real.exp_eq_one_iff]; ring

/-- The truncated two point function. -/
def T (Y : I → Ω → ℝ) (P : Measure Ω) (a : ℝ) (i j l m : I) : ℝ :=
  ∫ ω, wick Y P i ω * wick Y P j ω * (cut a (Y l ω) * cut a (Y m ω)) ∂P

theorem integrable_T (a : ℝ) (i j l m : I) :
    Integrable (fun ω => wick Y P i ω * wick Y P j ω * (cut a (Y l ω) * cut a (Y m ω))) P := by
  refine (integrable_wick_mul hX hm hc i j).mul_bdd (c := 1) ?_ (ae_of_all _ fun ω => ?_)
  · exact (((continuous_cut a).measurable.comp (hm l)).mul ((continuous_cut a).measurable.comp (hm m))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _))]
    exact mul_le_one₀ (cut_le_one _ _) (cut_nonneg _ _) (cut_le_one _ _)

theorem T_eq (a : ℝ) (i j l m : I) : T Y P a i j l m = ∫ ω, Real.exp (covK Y P i j) *
    (cut a (Y l ω + (covK Y P l i + covK Y P l j)) * cut a (Y m ω + (covK Y P m i + covK Y P m j))) ∂P := by
  have h := integral_mul_tiltDensity hX hm hc (two i j 1 1) (fun x => cut a (x l) * cut a (x m))
    (((continuous_cut a).measurable.comp (measurable_pi_apply l)).mul ((continuous_cut a).measurable.comp (measurable_pi_apply m)))
  simp only [shift_two, one_mul] at h
  rw [integral_const_mul, ← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [wick_mul hX hm hc]; ring

theorem T_nonneg (a : ℝ) (i j l m : I) : 0 ≤ T Y P a i j l m :=
  integral_nonneg fun ω => mul_nonneg (mul_nonneg (wick_pos _ _).le (wick_pos _ _).le) (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _))

theorem integrable_T' (a c s s' : ℝ) (l m : I) :
    Integrable (fun ω => c * (cut a (Y l ω + s) * cut a (Y m ω + s'))) P := by
  have := hX.isProbabilityMeasure
  refine (Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)).const_mul c
  · exact (((continuous_cut a).measurable.comp ((hm l).add_const s)).mul
      ((continuous_cut a).measurable.comp ((hm m).add_const s'))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _))]
    exact mul_le_one₀ (cut_le_one _ _) (cut_nonneg _ _) (cut_le_one _ _)

/-- Replacing `i` by `i'` with almost the same covariances changes `T` by a small factor. -/
theorem T_le (a : ℝ) {i i' j l m : I} {e : ℝ} (h1 : |covK Y P i j - covK Y P i' j| ≤ e)
    (h2 : |covK Y P l i - covK Y P l i'| ≤ e) (h3 : |covK Y P m i - covK Y P m i'| ≤ e) :
    T Y P a i j l m ≤ Real.exp (2 * e) * T Y P a i' j l m := by
  rw [T_eq hX hm hc, T_eq hX hm hc, ← integral_const_mul]
  refine integral_mono (integrable_T' hX hm hc _ _ _ _ _ _) ((integrable_T' hX hm hc _ _ _ _ _ _).const_mul _) fun ω => ?_
  have e1 : Real.exp (covK Y P i j) ≤ Real.exp e * Real.exp (covK Y P i' j) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).2])
  have e2 := cut_shift (a := a) (x := Y l ω + (covK Y P l i + covK Y P l j)) (y := Y l ω + (covK Y P l i' + covK Y P l j))
    (e := e) (by rwa [show Y l ω + (covK Y P l i + covK Y P l j) - (Y l ω + (covK Y P l i' + covK Y P l j)) =
      covK Y P l i - covK Y P l i' by ring])
  have e3 := cut_shift (a := a) (x := Y m ω + (covK Y P m i + covK Y P m j)) (y := Y m ω + (covK Y P m i' + covK Y P m j))
    (e := e) (by rwa [show Y m ω + (covK Y P m i + covK Y P m j) - (Y m ω + (covK Y P m i' + covK Y P m j)) =
      covK Y P m i - covK Y P m i' by ring])
  have e4 : Real.exp (2 * e) = Real.exp e * (Real.exp (e / 2) * Real.exp (e / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine (mul_le_mul e1 (mul_le_mul e2 e3 (cut_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (cut_nonneg _ _)))
    (mul_nonneg (cut_nonneg _ _) (cut_nonneg _ _)) (by positivity)).trans (le_of_eq ?_)
  simp only [e4]; ring

theorem T_diff (a : ℝ) {i i' j l m : I} {e : ℝ} (h1 : |covK Y P i j - covK Y P i' j| ≤ e)
    (h2 : |covK Y P l i - covK Y P l i'| ≤ e) (h3 : |covK Y P m i - covK Y P m i'| ≤ e) :
    |T Y P a i j l m - T Y P a i' j l m| ≤ 2 * e * Real.exp (2 * e) * (T Y P a i j l m + T Y P a i' j l m) := by
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  have k1 := T_le hX hm hc a h1 h2 h3
  have k2 := T_le hX hm hc a (i := i') (i' := i) (j := j) (l := l) (m := m) (e := e) (by rwa [abs_sub_comm])
    (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
  have n1 := T_nonneg hX hm hc a i j l m
  have n2 := T_nonneg hX hm hc a i' j l m
  have hx : Real.exp (2 * e) - 1 ≤ 2 * e * Real.exp (2 * e) := by
    have := Real.add_one_le_exp (-(2 * e))
    have h := mul_le_mul_of_nonneg_right this (Real.exp_pos (2 * e)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have m1 := mul_le_mul_of_nonneg_right hx n1
  have m2 := mul_le_mul_of_nonneg_right hx n2
  have p : 0 ≤ 2 * e * Real.exp (2 * e) := by positivity
  have q1 := mul_nonneg p n1
  have q2 := mul_nonneg p n2
  rw [abs_le]; constructor <;> nlinarith

/-- Chernoff bound for `T`. -/
theorem T_bound (a : ℝ) (i j l m : I) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    T Y P a i j l m ≤ Real.exp (covK Y P i j + 2 * θ * a - θ * (covK Y P l i + covK Y P l j + covK Y P m i + covK Y P m j) +
      θ ^ 2 * (covK Y P l l + 2 * covK Y P l m + covK Y P m m) / 2) := by
  obtain ⟨k1, k2⟩ := integral_exp_two hX hm hc l m (-θ) (-θ)
  set s := covK Y P l i + covK Y P l j with hs
  set s' := covK Y P m i + covK Y P m j with hs'
  have hle : T Y P a i j l m ≤ ∫ ω, Real.exp (covK Y P i j + 2 * θ * a - θ * (s + s')) *
      Real.exp (-θ * Y l ω + -θ * Y m ω) ∂P := by
    rw [T_eq hX hm hc]
    refine integral_mono (integrable_T' hX hm hc _ _ _ _ _ _) (k1.const_mul _) fun ω => ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (cut_le h0 h1) (cut_le h0 h1) (cut_nonneg _ _) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [← Real.exp_add]; congr 1; ring
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, k2, ← Real.exp_add]; congr 1; rw [hs, hs']; ring

/-- The part which the truncation removes. -/
theorem removed (a : ℝ) (i l : I) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ ω, wick Y P i ω * (1 - cut a (Y l ω)) ∂P ≤ Real.exp (κ * (covK Y P l i - a) + κ ^ 2 * covK Y P l l / 2) := by
  have := hX.isProbabilityMeasure
  obtain ⟨k1, k2⟩ := integral_exp_two hX hm hc l l κ 0
  obtain ⟨k3, k4⟩ := integral_exp_two hX hm hc i l 1 κ
  have hle : ∫ ω, wick Y P i ω * (1 - cut a (Y l ω)) ∂P ≤ ∫ ω, Real.exp (-(covK Y P i i / 2) - κ * a) *
      Real.exp (1 * Y i ω + κ * Y l ω) ∂P := by
    refine integral_mono ((integral_wick hX hm hc i).1.mul_bdd (c := 1)
      (measurable_const.sub ((continuous_cut a).measurable.comp (hm l))).aestronglyMeasurable (ae_of_all _ fun ω => ?_))
      (k3.const_mul _) fun ω => ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [cut_nonneg a (Y l ω), cut_le_one a (Y l ω)]
    · refine (mul_le_mul_of_nonneg_left (one_sub_cut hκ) (wick_pos _ _).le).trans (le_of_eq ?_)
      simp only [wick, ← Real.exp_add]; congr 1; ring
  refine hle.trans (le_of_eq ?_)
  rw [integral_const_mul, k4, ← Real.exp_add, covK_comm l i]; congr 1; ring

end Gauss

end MoT.S03A1B
