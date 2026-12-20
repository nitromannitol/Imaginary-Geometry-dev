import IGBlueprint.Lib.N62_4ChartLawShift
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.PSeries

/-!
# Q007 §1: the analytic coordinate codes

Advisor answer 007 §1: for a real sequence `X`,
`A_X(z) = ∑ X_n z^n / (n+1)²` and `R_X(z) = ∫_0^z exp A_X`. "These are Borel power series
codes, with defaults on failure. Almost surely the first series converges absolutely on the
closed disk and `∑ n² |[z^n] A_X|² < ∞`, by summing expectations."

* `coef X n`, `logCode X` (`A_X`, a `tsum`, zero when the series fails) and
  `primCode X z = z ∫_0^1 exp A_X(t z) dt` (`R_X`).
* `measurable_logCode`, `measurable_primCode`: both evaluations are jointly Borel in `(X, z)`.
* `AbsGood X`, `SqGood X`, their measurability, and `ae_absGood`, `ae_sqGood` under `gauss`.
* `hasFPowerSeriesOnBall_logCode`, `differentiableOn_logCode`, `norm_logCode_le`.
* `hasDerivAt_primCode`: on the unit disk `R_X' = exp A_X`; `primCode_zero`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N62_4ChartLaw

/-! ### A Borel `tsum` -/

/-- A pointwise `tsum` of Borel complex functions is Borel (zero where it fails). -/
theorem measurable_tsum_complex {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℂ}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun a => ∑' n, f n a) :=
  (StronglyMeasurable.tsum fun n => (hf n).stronglyMeasurable).measurable

/-- Summability of a nonnegative real series as finiteness of its extended sum. -/
theorem summable_iff_ofReal_tsum_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    Summable f ↔ ∑' n, ENNReal.ofReal (f n) ≠ ∞ := by
  rw [show (fun n => ENNReal.ofReal (f n)) = fun n => ((f n).toNNReal : ℝ≥0∞) from rfl,
    ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  have : (fun n => ((f n).toNNReal : ℝ)) = f := funext fun n => Real.coe_toNNReal _ (hf n)
  rw [this]

/-! ### The codes -/

/-- The coefficients `X_n / (n+1)²` of the logarithmic-derivative code. -/
def coef (X : ℕ → ℝ) (n : ℕ) : ℂ := ((X n / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)

/-- The logarithmic-derivative code `A_X(z) = ∑ X_n z^n / (n+1)²`. -/
def logCode (X : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n, coef X n * z ^ n

/-- The map code `R_X(z) = ∫_0^z exp A_X = z ∫_0^1 exp A_X(t z) dt`. -/
def primCode (X : ℕ → ℝ) (z : ℂ) : ℂ := z * ∫ t in (0 : ℝ)..1, Complex.exp (logCode X (t * z))

theorem norm_coef (X : ℕ → ℝ) (n : ℕ) : ‖coef X n‖ = |X n| / ((n : ℝ) + 1) ^ 2 := by
  rw [coef, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) <
    ((n : ℝ) + 1) ^ 2)]

theorem measurable_coef (n : ℕ) : Measurable (fun X : ℕ → ℝ => coef X n) :=
  Complex.measurable_ofReal.comp ((measurable_pi_apply n).div_const _)

theorem measurable_logCode : Measurable (fun p : (ℕ → ℝ) × ℂ => logCode p.1 p.2) :=
  measurable_tsum_complex fun n =>
    ((measurable_coef n).comp measurable_fst).mul (measurable_snd.pow_const n)

theorem measurable_primCode : Measurable (fun p : (ℕ → ℝ) × ℂ => primCode p.1 p.2) := by
  have hF : Measurable (fun q : ((ℕ → ℝ) × ℂ) × ℝ =>
      Complex.exp (logCode q.1.1 ((q.2 : ℂ) * q.1.2))) :=
    Complex.measurable_exp.comp (measurable_logCode.comp ((measurable_fst.comp measurable_fst).prodMk
      ((Complex.measurable_ofReal.comp measurable_snd).mul (measurable_snd.comp measurable_fst))))
  have hI : Measurable (fun p : (ℕ → ℝ) × ℂ =>
      ∫ t in (0 : ℝ)..1, Complex.exp (logCode p.1 (t * p.2))) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable
  exact measurable_snd.mul hI

theorem primCode_zero (X : ℕ → ℝ) : primCode X 0 = 0 := by
  simp [primCode]

/-! ### The good events -/

/-- Absolute convergence of the code on the closed disk. -/
def AbsGood (X : ℕ → ℝ) : Prop := Summable fun n => |X n| / ((n : ℝ) + 1) ^ 2

/-- Square summability `∑ X_n² / (n+1)² < ∞`, which bounds `∑ n² |[z^n] A_X|²`. -/
def SqGood (X : ℕ → ℝ) : Prop := Summable fun n => X n ^ 2 / ((n : ℝ) + 1) ^ 2

theorem measurableSet_weighted {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    MeasurableSet {X : ℕ → ℝ | Summable fun n : ℕ => g (X n) / ((n : ℝ) + 1) ^ 2} := by
  have hE : {X : ℕ → ℝ | Summable fun n : ℕ => g (X n) / ((n : ℝ) + 1) ^ 2} =
      {X | ∑' n : ℕ, ENNReal.ofReal (g (X n) / ((n : ℝ) + 1) ^ 2) ≠ ∞} := by
    ext X
    exact summable_iff_ofReal_tsum_ne_top fun n => div_nonneg (hg0 _) (by positivity)
  rw [hE]
  have hm : ∀ n : ℕ, Measurable (fun X : ℕ → ℝ => ENNReal.ofReal (g (X n) / ((n : ℝ) + 1) ^ 2)) :=
    fun n => ENNReal.measurable_ofReal.comp ((hg.comp (measurable_pi_apply n)).div_const _)
  exact (Measurable.tsum hm) (measurableSet_singleton ∞).compl

theorem measurableSet_absGood : MeasurableSet {X : ℕ → ℝ | AbsGood X} :=
  measurableSet_weighted (g := fun x : ℝ => |x|) continuous_abs.measurable fun x => abs_nonneg x

theorem measurableSet_sqGood : MeasurableSet {X : ℕ → ℝ | SqGood X} :=
  measurableSet_weighted (g := fun x : ℝ => x ^ 2) (continuous_pow 2).measurable
    fun x => sq_nonneg x

theorem map_eval_gauss (n : ℕ) : gauss.map (fun X : ℕ → ℝ => X n) = gaussianReal 0 1 := by
  unfold gauss
  exact Measure.infinitePi_map_eval _ n

/-- Summing expectations: a weighted series of a coordinate function with finite Gaussian mean
converges almost surely. -/
theorem ae_summable_weighted {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hint : ∫⁻ x, ENNReal.ofReal (g x) ∂gaussianReal 0 1 ≠ ∞) :
    ∀ᵐ X ∂gauss, Summable fun n : ℕ => g (X n) / ((n : ℝ) + 1) ^ 2 := by
  set c := ∫⁻ x, ENNReal.ofReal (g x) ∂gaussianReal 0 1 with hc
  have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := fun n => by positivity
  have hm : ∀ n, Measurable (fun X : ℕ → ℝ => ENNReal.ofReal (g (X n) / ((n : ℝ) + 1) ^ 2)) :=
    fun n => ENNReal.measurable_ofReal.comp ((hg.comp (measurable_pi_apply n)).div_const _)
  have hterm : ∀ n : ℕ, ∫⁻ X, ENNReal.ofReal (g (X n) / ((n : ℝ) + 1) ^ 2) ∂gauss =
      c * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have h1 : (fun X : ℕ → ℝ => ENNReal.ofReal (g (X n) / ((n : ℝ) + 1) ^ 2)) =
        fun X => ENNReal.ofReal (g (X n)) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
      funext X
      rw [← ENNReal.ofReal_mul (hg0 _), mul_one_div]
    have hmn : Measurable (fun X : ℕ → ℝ => ENNReal.ofReal (g (X n))) :=
      ENNReal.measurable_ofReal.comp (hg.comp (measurable_pi_apply n))
    have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg
    rw [h1, lintegral_mul_const _ hmn]
    congr 1
    rw [hc, ← map_eval_gauss n, lintegral_map hm1 (measurable_pi_apply n)]
  have hsum : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have hfin : ∫⁻ X, ∑' n, ENNReal.ofReal (g (X n) / ((n : ℝ) + 1) ^ 2) ∂gauss ≠ ∞ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.mul_ne_top hint ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (Measurable.tsum hm).aemeasurable hfin] with X hX
  exact (summable_iff_ofReal_tsum_ne_top fun n => div_nonneg (hg0 _) (hpos n).le).2 hX.ne

theorem ae_absGood : ∀ᵐ X ∂gauss, AbsGood X := by
  refine ae_summable_weighted (g := fun x : ℝ => |x|) continuous_abs.measurable
    (fun x => abs_nonneg x) ?_
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  exact hi.lintegral_lt_top.ne

theorem ae_sqGood : ∀ᵐ X ∂gauss, SqGood X := by
  refine ae_summable_weighted (g := fun x : ℝ => x ^ 2) (continuous_pow 2).measurable
    (fun x => sq_nonneg x) ?_
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact hi.lintegral_lt_top.ne

/-! ### Analytic facts -/

theorem summable_norm_coef {X : ℕ → ℝ} (hX : AbsGood X) : Summable fun n => ‖coef X n‖ := by
  simp_rw [norm_coef]
  exact hX

/-- The code has its coefficients as power series on the unit disk. -/
theorem hasFPowerSeriesOnBall_logCode {X : ℕ → ℝ} (hX : AbsGood X) :
    HasFPowerSeriesOnBall (logCode X) (FormalMultilinearSeries.ofScalars ℂ (coef X)) 0 1 := by
  set p := FormalMultilinearSeries.ofScalars ℂ (coef X)
  have hr : (1 : ℝ≥0∞) ≤ p.radius := by
    have := p.le_radius_of_summable_norm (r := 1) (by
      simp only [NNReal.coe_one, one_pow, mul_one, p, FormalMultilinearSeries.ofScalars_norm]
      exact summable_norm_coef hX)
    simpa using this
  have h := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hr)).mono one_pos hr
  have hsum : p.sum = logCode X := by
    funext z
    rw [show p.sum z = FormalMultilinearSeries.ofScalarsSum (coef X) z from rfl,
      FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul, logCode]
  rwa [hsum] at h

theorem differentiableOn_logCode {X : ℕ → ℝ} (hX : AbsGood X) :
    DifferentiableOn ℂ (logCode X) (ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_logCode hX).differentiableOn
  rwa [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, Metric.eball_coe, NNReal.coe_one] at h

theorem norm_logCode_le {X : ℕ → ℝ} (hX : AbsGood X) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖logCode X z‖ ≤ ∑' n, |X n| / ((n : ℝ) + 1) ^ 2 := by
  have hs : Summable fun n => ‖coef X n * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_norm_coef hX)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) hX)
  rw [norm_mul, norm_pow, norm_coef]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)

/-- **`R_X' = exp A_X` on the unit disk.** -/
theorem hasDerivAt_primCode {X : ℕ → ℝ} (hX : AbsGood X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (primCode X) (Complex.exp (logCode X z)) z := by
  have hd : DifferentiableOn ℂ (fun w => Complex.exp (logCode X w)) (ball 0 1) :=
    (differentiableOn_logCode hX).cexp
  obtain ⟨g, hg0, hg⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hseg : ∀ w ∈ ball (0 : ℂ) 1, ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    intro w hw t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [mem_ball_zero_iff] at hw
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hw
  have heq : ∀ w ∈ ball (0 : ℂ) 1, primCode X w = g w := by
    intro w hw
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => g ((s : ℂ) * w)) (Complex.exp (logCode X ((t : ℂ) * w)) * w) t := by
      intro t ht
      have h1 : HasDerivAt (fun u : ℂ => g (u * w)) (Complex.exp (logCode X ((t : ℂ) * w)) * w)
          (t : ℂ) := by
        have := (hg _ (hseg w hw t ht)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const w)
        simp only [id, one_mul] at this
        exact this
      exact h1.comp_ofReal
    have hcont : ContinuousOn (fun t : ℝ => Complex.exp (logCode X ((t : ℂ) * w)) * w)
        (Set.uIcc 0 1) := by
      refine (ContinuousOn.mul ?_ continuousOn_const)
      refine hd.continuousOn.comp (Continuous.continuousOn (by fun_prop)) ?_
      intro t ht
      exact hseg w hw t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hg0, sub_zero] at hftc
    rw [primCode, ← hftc, ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  have hev : primCode X =ᶠ[𝓝 z] g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq
  exact (hg z hz).congr_of_eventuallyEq hev

theorem differentiableOn_primCode {X : ℕ → ℝ} (hX : AbsGood X) :
    DifferentiableOn ℂ (primCode X) (ball 0 1) :=
  fun _ hz => (hasDerivAt_primCode hX hz).differentiableAt.differentiableWithinAt

end IGBlueprint.Lib.N62_4ChartLaw
