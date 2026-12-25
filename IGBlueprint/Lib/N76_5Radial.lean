import IGBlueprint.Lib.N76_4ConeField
import IGBlueprint.S76LimitData

/-!
Lemma 76.5: on a sample of the thin quantum cone, the plane field tested against a radial bump
equals the smoothed axis plus the linear drift.  The radial test is the limit of tests that vanish
near the positive real axis; those are pulled back from the cylinder, where the random part is the
lateral field, and their variance tends to zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real ContDiff Distributions FourierTransform LineDeriv InnerProductSpace

namespace IGBlueprint.N765

open IGBlueprint LQGMetric IGBlueprint.Lib.N76_4Cone IGBlueprint.Lib.N59_2Fin

/-! ### Interpolation for the Sobolev norm of order `1/8` -/

lemma weight_young {x R : ℝ} (hx : 1 ≤ x) (hR : 1 ≤ R) :
    x ^ (1/8 : ℝ) ≤ R ^ (1/8 : ℝ) + R ^ (-(7/8) : ℝ) * x := by
  have hx0 : 0 < x := by linarith
  have hR0 : 0 < R := by linarith
  rcases le_total x R with h | h
  · have h1 := Real.rpow_le_rpow hx0.le h (by norm_num : (0:ℝ) ≤ 1/8)
    have h2 : 0 ≤ R ^ (-(7/8) : ℝ) * x := mul_nonneg (Real.rpow_nonneg hR0.le _) hx0.le
    linarith
  · have e : x ^ (1/8 : ℝ) = x ^ (-(7/8) : ℝ) * x := by
      conv_rhs => rw [show x ^ (-(7/8) : ℝ) * x = x ^ (-(7/8) : ℝ) * x ^ (1:ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hx0]
      norm_num
    have h1 : x ^ (-(7/8) : ℝ) ≤ R ^ (-(7/8) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hR0 h (by norm_num)
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right h1 hx0.le
    have h3 : 0 ≤ R ^ (1/8 : ℝ) := Real.rpow_nonneg hR0.le _
    linarith

lemma sob_interp {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) {R : ℝ}
    (hR : 1 ≤ R) :
    InteractingSLE.Sobolev.sobolevSq (1/8) u
      ≤ ENNReal.ofReal (R ^ (1/8 : ℝ)) * (∫⁻ x, ENNReal.ofReal (u x ^ 2))
        + ENNReal.ofReal (R ^ (-(7/8) : ℝ)) * ((∫⁻ x, ENNReal.ofReal (u x ^ 2))
          + (∫⁻ x, ENNReal.ofReal (fderiv ℝ u x (bas 0) ^ 2))
          + ∫⁻ x, ENNReal.ofReal (fderiv ℝ u x (bas 1) ^ 2)) := by
  set S := InteractingSLE.Sobolev.schwartzCplx hu huc with hS
  set a := ENNReal.ofReal (R ^ (1/8 : ℝ))
  set b := ENNReal.ofReal (R ^ (-(7/8) : ℝ))
  have hin : ∀ ξ : ℂ, ⟪ξ, bas 0⟫_ℝ = ξ.re ∧ ⟪ξ, bas 1⟫_ℝ = ξ.im := by
    intro ξ
    constructor <;> simp [bas, Complex.inner]
  set F0 : ℂ → ℝ≥0∞ := fun ξ => ENNReal.ofReal (‖(𝓕 S : SchwartzMap ℂ ℂ) ξ‖ ^ 2) with hF0
  set F : Fin 2 → ℂ → ℝ≥0∞ := fun k ξ =>
    ENNReal.ofReal (‖(𝓕 (∂^{fun _ : Fin 1 => bas k} S) : SchwartzMap ℂ ℂ) ξ‖ ^ 2) with hF
  have hm : ∀ f : SchwartzMap ℂ ℂ, Measurable fun ξ => ENNReal.ofReal (‖f ξ‖ ^ 2) := fun f =>
    ((f.continuous.norm.pow 2).measurable).ennreal_ofReal
  have hpt : ∀ ξ, ENNReal.ofReal (‖𝓕 (InteractingSLE.Sobolev.cplx u) ξ‖ ^ 2
        * InteractingSLE.Sobolev.sobWeight (1/8) ξ)
      ≤ a * F0 ξ + b * (F0 ξ + F 0 ξ + F 1 ξ) := by
    intro ξ
    rw [InteractingSLE.Sobolev.fourier_cplx_eq hu huc]
    set N := ‖(𝓕 S : SchwartzMap ℂ ℂ) ξ‖ with hN
    have hk : ∀ k : Fin 2, F k ξ = ENNReal.ofReal ((2 * π * |⟪ξ, bas k⟫_ℝ| * N) ^ 2) := by
      intro k
      simp only [hF]
      rw [norm_fourier_iter]
      simp [hN]
    have h0 : F0 ξ = ENNReal.ofReal (N ^ 2) := rfl
    rw [hk 0, hk 1, h0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity))
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hy := weight_young (x := 1 + ‖ξ‖ ^ 2) (by nlinarith [norm_nonneg ξ]) hR
    have hpi : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hw : InteractingSLE.Sobolev.sobWeight (1/8) ξ = (1 + ‖ξ‖ ^ 2) ^ (1/8 : ℝ) := rfl
    rw [hw, (hin ξ).1, (hin ξ).2]
    have hb0 : 0 ≤ R ^ (-(7/8) : ℝ) := Real.rpow_nonneg (by linarith) _
    have h2 : (1 + ‖ξ‖ ^ 2) * N ^ 2
        ≤ N ^ 2 + (2 * π * |ξ.re| * N) ^ 2 + (2 * π * |ξ.im| * N) ^ 2 := by
      have e : ∀ t : ℝ, (2 * π * |t| * N) ^ 2 = (2 * π) ^ 2 * (t ^ 2 * N ^ 2) := by
        intro t
        rw [← sq_abs t]
        ring
      rw [e, e, hx]
      have h3 := le_mul_of_one_le_left (mul_nonneg (sq_nonneg ξ.re) (sq_nonneg N)) hpi
      have h4 := le_mul_of_one_le_left (mul_nonneg (sq_nonneg ξ.im) (sq_nonneg N)) hpi
      nlinarith
    calc N ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (1/8 : ℝ)
        ≤ N ^ 2 * (R ^ (1/8 : ℝ) + R ^ (-(7/8) : ℝ) * (1 + ‖ξ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hy (sq_nonneg N)
      _ = R ^ (1/8 : ℝ) * N ^ 2 + R ^ (-(7/8) : ℝ) * ((1 + ‖ξ‖ ^ 2) * N ^ 2) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left h2 hb0
          linarith
  have hP0 : ∫⁻ ξ, F0 ξ = ∫⁻ x, ENNReal.ofReal (u x ^ 2) := by
    rw [hF0]
    simp only
    rw [lintegral_plancherel]
    refine lintegral_congr fun x => ?_
    rw [hS, InteractingSLE.Sobolev.coe_schwartzCplx]
    simp [InteractingSLE.Sobolev.cplx]
  have hPk : ∀ k, ∫⁻ ξ, F k ξ = ∫⁻ x, ENNReal.ofReal (fderiv ℝ u x (bas k) ^ 2) := by
    intro k
    simp only [hF]
    rw [lintegral_plancherel]
    refine lintegral_congr fun x => ?_
    rw [hS, iter_apply hu huc, iteratedFDeriv_one_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have m0 : Measurable F0 := hm _
  have mk : ∀ k, Measurable (F k) := fun k => hm _
  calc InteractingSLE.Sobolev.sobolevSq (1/8) u
      ≤ ∫⁻ ξ, (a * F0 ξ + b * (F0 ξ + F 0 ξ + F 1 ξ)) := lintegral_mono hpt
    _ = a * (∫⁻ ξ, F0 ξ) + b * ((∫⁻ ξ, F0 ξ) + (∫⁻ ξ, F 0 ξ) + ∫⁻ ξ, F 1 ξ) := by
        rw [lintegral_add_left (m0.const_mul a), lintegral_const_mul a m0,
          lintegral_const_mul b ((m0.fun_add (mk 0)).fun_add (mk 1)),
          lintegral_add_left (m0.fun_add (mk 0)), lintegral_add_left m0]
    _ = _ := by rw [hP0, hPk 0, hPk 1]

/-! ### The radial test and its cuts -/

/-- The radial test at height `y`: it has integral `∫ φ` and reads the field near `|z| = e^{-y}`. -/
def radTest (φ : ℝ → ℝ) (y : ℝ) (w : ℂ) : ℝ := φ (-Real.log ‖w‖ - y) / (2 * π * ‖w‖ ^ 2)

def cut (n : ℕ) (w : ℂ) : ℝ := Real.smoothTransition (((n:ℝ) + 1) ^ 2 * (1 - w.re / ‖w‖) - 1)

def radCut (φ : ℝ → ℝ) (y : ℝ) (n : ℕ) (w : ℂ) : ℝ := radTest φ y w * cut n w

def annulus (y : ℝ) : Set ℂ :=
  Metric.closedBall 0 (Real.exp (-y)) ∩ (Metric.ball 0 (Real.exp (-(y+1))))ᶜ

lemma isCompact_annulus (y : ℝ) : IsCompact (annulus y) :=
  (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl

lemma norm_pos_of_mem {y : ℝ} {w : ℂ} (hw : w ∈ annulus y) : Real.exp (-(y+1)) ≤ ‖w‖ := by
  simpa [annulus, Metric.mem_ball, dist_zero_right] using hw.2

lemma ne_of_mem {y : ℝ} {w : ℂ} (hw : w ∈ annulus y) : w ≠ 0 :=
  norm_pos_iff.1 ((Real.exp_pos _).trans_le (norm_pos_of_mem hw))

section

variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo (0:ℝ) 1)

include hφs in
lemma phi_zero {t : ℝ} (ht : t ∉ Ioo (0:ℝ) 1) : φ t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => ht (hφs h)

include hφs in
lemma radTest_mem {y : ℝ} {w : ℂ} (h : radTest φ y w ≠ 0) : w ∈ annulus y := by
  have h1 : φ (-Real.log ‖w‖ - y) ≠ 0 := fun e => h (by simp [radTest, e])
  have h2 : ‖w‖ ≠ 0 := fun e => h (by simp [radTest, e])
  have hw : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) h2.symm
  have h3 : -Real.log ‖w‖ - y ∈ Ioo (0:ℝ) 1 := by
    by_contra c
    exact h1 (phi_zero hφs c)
  have h4 : Real.log ‖w‖ ≤ -y := by linarith [h3.1]
  have h5 : -(y+1) ≤ Real.log ‖w‖ := by linarith [h3.2]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (Real.log_le_iff_le_exp hw).1 h4
  · rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    exact (Real.le_log_iff_exp_le hw).1 h5

include hφs in
lemma radTest_near_zero (y : ℝ) : radTest φ y =ᶠ[𝓝 0] fun _ => 0 := by
  have h : Metric.ball (0:ℂ) (Real.exp (-(y+1))) ∈ 𝓝 (0:ℂ) :=
    Metric.ball_mem_nhds _ (Real.exp_pos _)
  filter_upwards [h] with w hw
  by_contra c
  exact (radTest_mem hφs c).2 hw

include hφ hφs in
lemma radTest_contDiff (y : ℝ) : ContDiff ℝ ∞ (radTest φ y) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    exact contDiffAt_const.congr_of_eventuallyEq (radTest_near_zero hφs y)
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ hw
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  refine ContDiffAt.div ?_ (contDiffAt_const.mul (hn.pow 2)) (by positivity)
  exact hφ.contDiffAt.comp w ((hn.log h0).neg.sub contDiffAt_const)

include hφs in
lemma radTest_tsupport (y : ℝ) : tsupport (radTest φ y) ⊆ annulus y :=
  closure_minimal (fun _ h => radTest_mem hφs h) (isCompact_annulus y).isClosed

lemma cut_contDiffAt (n : ℕ) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (cut n) w := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) w := contDiffAt_norm ℝ hw
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hre : ContDiffAt ℝ ∞ (fun w : ℂ => w.re) w := Complex.reCLM.contDiff.contDiffAt
  refine Real.smoothTransition.contDiff.contDiffAt.comp w ?_
  exact (contDiffAt_const.mul (contDiffAt_const.sub (hre.div hn h0))).sub contDiffAt_const

include hφ hφs in
lemma radCut_contDiff (y : ℝ) (n : ℕ) : ContDiff ℝ ∞ (radCut φ y n) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [radTest_near_zero hφs y] with z hz
    simp [radCut, hz]
  exact (radTest_contDiff hφ hφs y).contDiffAt.mul (cut_contDiffAt n hw)

include hφs in
lemma radCut_tsupport (y : ℝ) (n : ℕ) : tsupport (radCut φ y n) ⊆ annulus y :=
  (tsupport_mul_subset_left (f := radTest φ y) (g := cut n)).trans (radTest_tsupport hφs y)

/-- The radial test as a test function on the plane. -/
def radT (y : ℝ) : TestC :=
  ⟨radTest φ y, radTest_contDiff hφ hφs y,
    (isCompact_annulus y).of_isClosed_subset (isClosed_tsupport _) (radTest_tsupport hφs y),
    subset_univ _⟩

def cutT (y : ℝ) (n : ℕ) : TestC :=
  ⟨radCut φ y n, radCut_contDiff hφ hφs y n,
    (isCompact_annulus y).of_isClosed_subset (isClosed_tsupport _) (radCut_tsupport hφs y n),
    subset_univ _⟩

lemma cut_nonneg (n : ℕ) (w : ℂ) : 0 ≤ cut n w := Real.smoothTransition.nonneg _
lemma cut_le_one (n : ℕ) (w : ℂ) : cut n w ≤ 1 := Real.smoothTransition.le_one _

lemma cut_tendsto {w : ℂ} (hw : w.im ≠ 0) : ∀ᶠ n in atTop, cut n w = 1 := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => hw (by simp [e])
  have hlt : w.re / ‖w‖ < 1 := by
    rw [div_lt_one h0]
    exact lt_of_le_of_lt (le_abs_self _) (Complex.abs_re_lt_norm.2 hw)
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ 2 * (1 - w.re / ‖w‖)) atTop atTop := by
    refine Tendsto.atTop_mul_const (by linarith) ?_
    exact (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually_ge_atTop 2] with n hn
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-! ### The cuts converge in `H^{1/8}` -/

lemma exists_deriv_bound :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x, |deriv Real.smoothTransition x| ≤ L) ∧
      ∀ x, deriv Real.smoothTransition x ≠ 0 → x ∈ Icc (0:ℝ) 1 := by
  have hsupp : ∀ x, deriv Real.smoothTransition x ≠ 0 → x ∈ Icc (0:ℝ) 1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra c
      refine hx ?_
      have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 c)] with z hz
        exact Real.smoothTransition.zero_of_nonpos hz.le
      rw [e.deriv_eq, deriv_const]
    · by_contra c
      refine hx ?_
      have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 c)] with z hz
        exact Real.smoothTransition.one_of_one_le hz.le
      rw [e.deriv_eq, deriv_const]
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun x => ?_, hsupp⟩
  by_cases h : deriv Real.smoothTransition x = 0
  · simp [h]
  exact (hL x (hsupp x h)).trans (le_max_left _ _)

lemma im_le_of {w : ℂ} {m : ℝ} (hm : 1 ≤ m) (h : m ^ 2 * (1 - w.re / ‖w‖) ≤ 2) (hw : w ≠ 0) :
    |w.im| ≤ 2 * ‖w‖ / m := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hm0 : 0 < m := by linarith
  have h1 : ‖w‖ - w.re ≤ 2 * ‖w‖ / m ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h h0.le
    have e : m ^ 2 * (1 - w.re / ‖w‖) * ‖w‖ = (‖w‖ - w.re) * m ^ 2 := by
      field_simp
    linarith
  have h2 : ‖w‖ + w.re ≤ 2 * ‖w‖ := by
    linarith [le_abs_self w.re, Complex.abs_re_le_norm w]
  have h3 : 0 ≤ ‖w‖ + w.re := by
    linarith [neg_le_abs w.re, Complex.abs_re_le_norm w]
  have h4 : w.im ^ 2 = (‖w‖ - w.re) * (‖w‖ + w.re) := by
    have : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  have h5 : w.im ^ 2 ≤ (2 * ‖w‖ / m) ^ 2 := by
    rw [h4]
    calc (‖w‖ - w.re) * (‖w‖ + w.re) ≤ (2 * ‖w‖ / m ^ 2) * (2 * ‖w‖) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ = (2 * ‖w‖ / m) ^ 2 := by
          field_simp
  exact abs_le_of_sq_le_sq h5 (by positivity)

/-- The derivative of `re w / |w|` in the direction `v`. -/
lemma hasDerivAt_cos {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => (w + t • v).re / ‖w + t • v‖)
      (w.im * (v.re * w.im - w.re * v.im) / ‖w‖ ^ 3) 0 := by
  have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : ∀ z : ℂ, ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    intro z
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  have hre : HasDerivAt (fun t : ℝ => w.re + t * v.re) v.re 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.re).const_add w.re
  have him : HasDerivAt (fun t : ℝ => w.im + t * v.im) v.im 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.im).const_add w.im
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt ((w.re + t * v.re) ^ 2 + (w.im + t * v.im) ^ 2))
      ((w.re * v.re + w.im * v.im) / ‖w‖) 0 := by
    have h := ((hre.fun_pow 2).fun_add (him.fun_pow 2)).sqrt (by
      simp only [zero_mul, add_zero]
      rw [← hsq]
      exact pow_ne_zero 2 h0)
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
    rw [← hn w]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  have h := hre.fun_div hs (by
    simp only [zero_mul, add_zero]
    rw [← hn w]
    exact h0)
  have e : (fun t : ℝ => (w + t • v).re / ‖w + t • v‖)
      = fun t => (w.re + t * v.re) / Real.sqrt ((w.re + t * v.re) ^ 2 + (w.im + t * v.im) ^ 2) := by
    funext t
    rw [hn (w + t • v)]
    simp
  rw [e]
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero]
  rw [← hn w]
  field_simp
  linear_combination v.re * hsq

include hφ hφs in
lemma exists_cut_bounds (y : ℝ) : ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ (∀ w, |radTest φ y w| ≤ M0) ∧
    ∀ n : ℕ, ∀ v : ℂ, ‖v‖ ≤ 1 → ∀ w,
      |fderiv ℝ (fun z => radTest φ y z - radCut φ y n z) w v| ≤ M1 * ((n:ℝ) + 1) := by
  obtain ⟨L, hL0, hL, hLs⟩ := exists_deriv_bound
  have hc := radTest_contDiff hφ hφs y
  have hcs : HasCompactSupport (radTest φ y) := (radT hφ hφs y).hasCompactSupport
  obtain ⟨M0, hM0⟩ := hcs.exists_bound_of_continuous hc.continuous
  obtain ⟨D, hD⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set r0 := Real.exp (-(y+1)) with hr0
  have hr : 0 < r0 := Real.exp_pos _
  refine ⟨M0, D + M0 * L * 2 / r0, hM00, by positivity, hM0, fun n v hv w => ?_⟩
  set m : ℝ := (n:ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by
    rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrhs : 0 ≤ (D + M0 * L * 2 / r0) * m := by
    have : 0 ≤ D + M0 * L * 2 / r0 := by positivity
    exact mul_nonneg this (by linarith)
  by_cases hw : w = 0
  · have e : (fun z => radTest φ y z - radCut φ y n z) =ᶠ[𝓝 w] fun _ => 0 := by
      rw [hw]
      filter_upwards [radTest_near_zero hφs y] with z hz
      simp [radCut, hz]
    rw [e.fderiv_eq]
    simpa using hrhs
  have hu : ContDiff ℝ ∞ fun z => radTest φ y z - radCut φ y n z :=
    hc.sub (radCut_contDiff hφ hφs y n)
  -- derivative along the line through `w` in direction `v`
  have hline : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add w
  have hw0 : w + (0:ℝ) • v = w := by simp
  have hchi : HasDerivAt (fun t : ℝ => radTest φ y (w + t • v)) (fderiv ℝ (radTest φ y) w v) 0 := by
    have h := ((hc.differentiable (by simp)) (w + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [hw0] at h
  set A : ℝ := m ^ 2 * (1 - w.re / ‖w‖) - 1 with hA
  set dc : ℝ := w.im * (v.re * w.im - w.re * v.im) / ‖w‖ ^ 3 with hdc
  have hcut : HasDerivAt (fun t : ℝ => cut n (w + t • v))
      (deriv Real.smoothTransition A * (m ^ 2 * (0 - dc))) 0 := by
    have h1 := (((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (hasDerivAt_cos hw v)).const_mul
      (m ^ 2)).sub_const 1
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition A)
        (m ^ 2 * (1 - (w + (0:ℝ) • v).re / ‖w + (0:ℝ) • v‖) - 1) := by
      rw [hw0]
      exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero A).hasDerivAt
    exact h2.comp 0 h1
  have hprod := hchi.fun_sub (hchi.fun_mul hcut)
  have hval : fderiv ℝ (fun z => radTest φ y z - radCut φ y n z) w v
      = fderiv ℝ (radTest φ y) w v * (1 - cut n w)
        - radTest φ y w * (deriv Real.smoothTransition A * (m ^ 2 * (0 - dc))) := by
    have h := ((hu.differentiable (by simp)) (w + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
    rw [hw0] at h
    have h' := h.unique hprod
    rw [h', hw0]
    ring
  rw [hval]
  refine (abs_sub _ _).trans ?_
  have t1 : |fderiv ℝ (radTest φ y) w v * (1 - cut n w)| ≤ D * m := by
    rw [abs_mul]
    have a1 : |fderiv ℝ (radTest φ y) w v| ≤ D := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (radTest φ y) w).le_opNorm v).trans ?_
      calc ‖fderiv ℝ (radTest φ y) w‖ * ‖v‖ ≤ D * 1 := mul_le_mul (hD w) hv (norm_nonneg _) hD0
        _ = D := mul_one D
    have a2 : |1 - cut n w| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [cut_le_one n w], by linarith [cut_nonneg n w]⟩
    exact mul_le_mul a1 (a2.trans hm1) (abs_nonneg _) hD0
  have t2 : |radTest φ y w * (deriv Real.smoothTransition A * (m ^ 2 * (0 - dc)))|
      ≤ M0 * L * 2 / r0 * m := by
    have hpos : 0 ≤ M0 * L * 2 / r0 * m := by
      have : 0 ≤ M0 * L * 2 / r0 := by positivity
      exact mul_nonneg this (by linarith)
    by_cases hz : radTest φ y w = 0
    · simpa [hz] using hpos
    by_cases hd : deriv Real.smoothTransition A = 0
    · simpa [hd] using hpos
    have hmem := radTest_mem hφs hz
    have hnw : r0 ≤ ‖w‖ := norm_pos_of_mem hmem
    have hn0 : 0 < ‖w‖ := hr.trans_le hnw
    have hIcc := hLs A hd
    have him : |w.im| ≤ 2 * ‖w‖ / m := by
      refine im_le_of hm1 ?_ hw
      have := hIcc.2
      rw [hA] at this
      linarith
    have hcross : |v.re * w.im - w.re * v.im| ≤ ‖w‖ := by
      have e : v.re * w.im - w.re * v.im = ((starRingEnd ℂ) v * w).im := by
        simp [Complex.mul_im]
        ring
      rw [e]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      calc ‖v‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
        _ = ‖w‖ := one_mul _
    have hdcb : |dc| ≤ 2 / (r0 * m) := by
      rw [hdc, abs_div, abs_mul, abs_of_pos (pow_pos hn0 3)]
      have h1 : |w.im| * |v.re * w.im - w.re * v.im| ≤ (2 * ‖w‖ / m) * ‖w‖ :=
        mul_le_mul him hcross (abs_nonneg _) (by positivity)
      refine (div_le_div_of_nonneg_right h1 (pow_nonneg hn0.le 3)).trans ?_
      have e : (2 * ‖w‖ / m) * ‖w‖ / ‖w‖ ^ 3 = 2 / (‖w‖ * m) := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hnw (by linarith))
    rw [abs_mul, abs_mul, abs_mul, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg m)]
    have h2 : |deriv Real.smoothTransition A| * (m ^ 2 * |dc|) ≤ L * (m ^ 2 * (2 / (r0 * m))) :=
      mul_le_mul (hL A) (mul_le_mul_of_nonneg_left hdcb (sq_nonneg m))
        (mul_nonneg (sq_nonneg m) (abs_nonneg _)) hL0
    refine (mul_le_mul (hM0 w) h2 (mul_nonneg (abs_nonneg _)
      (mul_nonneg (sq_nonneg m) (abs_nonneg _))) hM00).trans (le_of_eq ?_)
    have hm0 : m ≠ 0 := by linarith
    field_simp
  calc _ ≤ D * m + M0 * L * 2 / r0 * m := add_le_add t1 t2
    _ = (D + M0 * L * 2 / r0) * m := by ring

lemma volume_box (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume {w : ℂ | |w.re| ≤ a ∧ |w.im| ≤ b} = ENNReal.ofReal (2 * a * (2 * b)) := by
  have e : {w : ℂ | |w.re| ≤ a ∧ |w.im| ≤ b}
      = Complex.measurableEquivRealProd ⁻¹' (Icc (-a) a ×ˢ Icc (-b) b) := by
    ext w
    simp [Complex.measurableEquivRealProd_apply, abs_le]
    tauto
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  ring_nf

include hφ hφs in
lemma sob_cut_tendsto (y : ℝ) :
    Tendsto (fun n => IGBlueprint.sobolevSq (1/8) (fun w => radTest φ y w - radCut φ y n w))
      atTop (𝓝 0) := by
  obtain ⟨M0, M1, hM0, hM1, hb0, hb1⟩ := exists_cut_bounds hφ hφs y
  set R0 := Real.exp (-y) with hR0
  have hR : 0 < R0 := Real.exp_pos _
  set u : ℕ → ℂ → ℝ := fun n w => radTest φ y w - radCut φ y n w with hu
  have hud : ∀ n, ContDiff ℝ ∞ (u n) := fun n =>
    (radTest_contDiff hφ hφs y).sub (radCut_contDiff hφ hφs y n)
  set B : ℕ → Set ℂ := fun n => {w | |w.re| ≤ R0 ∧ |w.im| ≤ 2 * R0 / ((n:ℝ)+1)} with hB
  have hBc : ∀ n, IsClosed (B n) := fun n =>
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hsub : ∀ n, tsupport (u n) ⊆ B n := by
    intro n
    refine closure_minimal (fun w hw => ?_) (hBc n)
    have h1 : radTest φ y w ≠ 0 := fun e => hw (by simp [hu, radCut, e])
    have h2 : cut n w ≠ 1 := fun e => hw (by simp [hu, radCut, e])
    have hmem := radTest_mem hφs h1
    have hn : ‖w‖ ≤ R0 := by simpa [annulus, dist_zero_right] using hmem.1
    have hm1 : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : ((n:ℝ)+1) ^ 2 * (1 - w.re / ‖w‖) ≤ 2 := by
      by_contra c
      exact h2 (Real.smoothTransition.one_of_one_le (by linarith [not_le.1 c]))
    have h4 := im_le_of hm1 h3 (ne_of_mem hmem)
    refine ⟨(Complex.abs_re_le_norm w).trans hn, h4.trans ?_⟩
    gcongr
  have hcs : ∀ n, HasCompactSupport (u n) := fun n =>
    ((radT hφ hφs y).hasCompactSupport.sub (cutT hφ hφs y n).hasCompactSupport)
  set m : ℕ → ℝ := fun n => (n:ℝ)+1 with hm
  have hm1 : ∀ n, 1 ≤ m n := fun n => by
    simp only [hm]; linarith [Nat.cast_nonneg (α := ℝ) n]
  set V : ℝ := 2 * R0 * (2 * (2 * R0)) with hV
  have hVol : ∀ n, volume (B n) = ENNReal.ofReal (V / m n) := by
    intro n
    have hm0 : 0 < m n := by linarith [hm1 n]
    rw [show B n = {w : ℂ | |w.re| ≤ R0 ∧ |w.im| ≤ 2 * R0 / m n} from rfl,
      volume_box _ _ hR.le (div_nonneg (by linarith) hm0.le)]
    congr 1
    rw [hV]
    ring
  have hint : ∀ (n : ℕ) (g : ℂ → ℝ) (C : ℝ), 0 ≤ C → (∀ w, |g w| ≤ C) → (∀ w, w ∉ B n → g w = 0) →
      ∫⁻ w, ENNReal.ofReal (g w ^ 2) ≤ ENNReal.ofReal (C ^ 2 * (V / m n)) := by
    intro n g C hC hg hz
    have h1 : ∀ w, ENNReal.ofReal (g w ^ 2)
        ≤ (B n).indicator (fun _ => ENNReal.ofReal (C ^ 2)) w := by
      intro w
      by_cases hw : w ∈ B n
      · rw [indicator_of_mem hw]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg w) 2
      · rw [indicator_of_notMem hw, hz w hw]
        simp
    refine (lintegral_mono h1).trans (le_of_eq ?_)
    rw [lintegral_indicator_const (hBc n).measurableSet, hVol, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hbu : ∀ n w, |u n w| ≤ M0 := by
    intro n w
    have e : u n w = radTest φ y w * (1 - cut n w) := by
      simp only [hu, radCut]; ring
    rw [e, abs_mul]
    have a2 : |1 - cut n w| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [cut_le_one n w], by linarith [cut_nonneg n w]⟩
    calc |radTest φ y w| * |1 - cut n w| ≤ M0 * 1 :=
          mul_le_mul (hb0 w) a2 (abs_nonneg _) hM0
      _ = M0 := mul_one _
  set I0 : ℕ → ℝ := fun n => M0 ^ 2 * (V / m n) with hI0
  set I1 : ℕ → ℝ := fun n => (M1 * m n) ^ 2 * (V / m n) with hI1
  have hV0 : 0 ≤ V := by positivity
  have hI00 : ∀ n, 0 ≤ I0 n := fun n =>
    mul_nonneg (sq_nonneg _) (div_nonneg hV0 (by linarith [hm1 n]))
  have hI10 : ∀ n, 0 ≤ I1 n := fun n =>
    mul_nonneg (sq_nonneg _) (div_nonneg hV0 (by linarith [hm1 n]))
  set G : ℕ → ℝ := fun n => (m n ^ 2) ^ (1/8 : ℝ) * I0 n
    + (m n ^ 2) ^ (-(7/8) : ℝ) * (I0 n + I1 n + I1 n) with hG
  have hmain : ∀ n, InteractingSLE.Sobolev.sobolevSq (1/8) (u n) ≤ ENNReal.ofReal (G n) := by
    intro n
    have hR1 : 1 ≤ m n ^ 2 := one_le_pow₀ (hm1 n)
    have h0 : ∫⁻ w, ENNReal.ofReal (u n w ^ 2) ≤ ENNReal.ofReal (I0 n) :=
      hint n (u n) M0 hM0 (hbu n) fun w hw => image_eq_zero_of_notMem_tsupport fun h => hw (hsub n h)
    have hd : ∀ k, ∫⁻ w, ENNReal.ofReal (fderiv ℝ (u n) w (bas k) ^ 2) ≤ ENNReal.ofReal (I1 n) := by
      intro k
      refine hint n (fun w => fderiv ℝ (u n) w (bas k)) (M1 * m n)
        (mul_nonneg hM1 (by linarith [hm1 n])) (fun w => hb1 n (bas k) (norm_bas k).le w) fun w hw => ?_
      have : fderiv ℝ (u n) w = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hw (hsub n (tsupport_fderiv_subset ℝ h))
      simp [this]
    refine (sob_interp (hud n) (hcs n) hR1).trans ?_
    have ha : 0 ≤ (m n ^ 2) ^ (1/8 : ℝ) := Real.rpow_nonneg (sq_nonneg _) _
    have hb : 0 ≤ (m n ^ 2) ^ (-(7/8) : ℝ) := Real.rpow_nonneg (sq_nonneg _) _
    have h00 := hI00 n
    have h11 := hI10 n
    rw [hG]
    simp only
    rw [ENNReal.ofReal_add (mul_nonneg ha h00) (mul_nonneg hb (by linarith)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_add (by linarith) h11,
      ENNReal.ofReal_add h00 h11]
    gcongr
    · exact hd 0
    · exact hd 1
  have hGt : Tendsto G atTop (𝓝 0) := by
    have hmt : Tendsto m atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hp : ∀ e : ℝ, 0 < e → Tendsto (fun n => m n ^ (-e)) atTop (𝓝 0) := fun e he =>
      (tendsto_rpow_neg_atTop he).comp hmt
    have e : ∀ n, G n = M0 ^ 2 * V * m n ^ (-(3/4) : ℝ)
        + M0 ^ 2 * V * m n ^ (-(11/4) : ℝ) + 2 * M1 ^ 2 * V * m n ^ (-(3/4) : ℝ) := by
      intro n
      have hm0 : 0 < m n := by linarith [hm1 n]
      have p : ∀ s : ℝ, (m n ^ 2) ^ s = m n ^ (2 * s) := by
        intro s
        rw [Real.rpow_mul hm0.le]
        norm_cast
      have q : ∀ (s : ℝ) (k : ℤ), m n ^ s * m n ^ k = m n ^ (s + k) := by
        intro s k
        rw [Real.rpow_add hm0, Real.rpow_intCast]
      have q1 : m n ^ (1/4 : ℝ) * (m n)⁻¹ = m n ^ (-(3/4) : ℝ) := by
        have := q (1/4) (-1)
        rw [zpow_neg_one] at this
        rw [this]; norm_num
      have q2 : m n ^ (-(7/4) : ℝ) * (m n)⁻¹ = m n ^ (-(11/4) : ℝ) := by
        have := q (-(7/4)) (-1)
        rw [zpow_neg_one] at this
        rw [this]; norm_num
      have q3 : m n ^ (-(7/4) : ℝ) * m n = m n ^ (-(3/4) : ℝ) := by
        have := q (-(7/4)) 1
        rw [zpow_one] at this
        rw [this]; norm_num
      have e1 : (m n ^ 2) ^ (1/8 : ℝ) = m n ^ (1/4 : ℝ) := by rw [p]; norm_num
      have e2 : (m n ^ 2) ^ (-(7/8) : ℝ) = m n ^ (-(7/4) : ℝ) := by rw [p]; norm_num
      have f0 : I0 n = M0 ^ 2 * V * (m n)⁻¹ := by
        simp only [hI0]; ring
      have f1 : I1 n = M1 ^ 2 * V * m n := by
        simp only [hI1]; field_simp
      simp only [hG]
      rw [e1, e2, f0, f1]
      linear_combination M0 ^ 2 * V * q1 + M0 ^ 2 * V * q2 + 2 * M1 ^ 2 * V * q3
    rw [show G = fun n => M0 ^ 2 * V * m n ^ (-(3/4) : ℝ)
        + M0 ^ 2 * V * m n ^ (-(11/4) : ℝ) + 2 * M1 ^ 2 * V * m n ^ (-(3/4) : ℝ) from funext e]
    have h1 := (hp (3/4) (by norm_num)).const_mul (M0 ^ 2 * V)
    have h2 := (hp (11/4) (by norm_num)).const_mul (M0 ^ 2 * V)
    have h3 := (hp (3/4) (by norm_num)).const_mul (2 * M1 ^ 2 * V)
    simpa using (h1.add h2).add h3
  set k : ℝ≥0∞ := ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ (1/8 : ℝ)) with hk
  have h5 : ∀ n, ENNReal.ofReal (IGBlueprint.sobolevSq (1/8) (u n)) ≤ k * ENNReal.ofReal (G n) :=
    fun n => (IGBlueprint.Lib.N4_7.sobIG_le (hud n) (hcs n) (s := 1/8) (by norm_num)).trans
      (mul_le_mul_right (hmain n) _)
  have hlim : Tendsto (fun n => k * ENNReal.ofReal (G n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := k) (ENNReal.tendsto_ofReal hGt)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h
  have h6 : Tendsto (fun n => ENNReal.ofReal (IGBlueprint.sobolevSq (1/8) (u n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) h5
  have h7 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
  refine h7.congr fun n => ?_
  have h0 : 0 ≤ IGBlueprint.sobolevSq (1/8) (u n) :=
    integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  exact ENNReal.toReal_ofReal h0

/-! ### The variance of the lateral part tends to zero -/

lemma testRad_radT (y : ℝ) : testRad (radT hφ hφs y) = radT hφ hφs y := by
  refine TestFunction.ext fun w => ?_
  show rad (radTest φ y) w = radTest φ y w
  have e : ∀ θ : ℝ, turned (radTest φ y) (θ, w) = radTest φ y w := by
    intro θ
    simp only [turned, radTest, norm_rot]
  unfold rad avg
  simp_rw [e]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  have : π - -π = 2 * π := by ring
  rw [this, inv_mul_cancel_left₀ (by positivity)]

include hφ hφs in
lemma energy_zero (y : ℝ) :
    ∫ x, radTest φ y x * ∫ z, (Real.log (max ‖x‖ ‖z‖) - Real.log ‖x - z‖) * radTest φ y z = 0 := by
  have h := logCov_lat (radT hφ hφs y)
  rw [testRad_radT, sub_self] at h
  refine h.symm.trans ?_
  simp [logCov]

include hφ hφs in
lemma energy_tendsto (y : ℝ) :
    Tendsto (fun n => ∫ x, radCut φ y n x
        * ∫ z, (Real.log (max ‖x‖ ‖z‖) - Real.log ‖x - z‖) * radCut φ y n z) atTop (𝓝 0) := by
  set χ := radTest φ y with hχ
  have hc : Continuous χ := (radTest_contDiff hφ hφs y).continuous
  have hs : HasCompactSupport χ := (radT hφ hφs y).hasCompactSupport
  set r0 := Real.exp (-(y+1)) with hr0
  have hr : 0 < r0 := Real.exp_pos _
  set k : ℂ → ℂ → ℝ := fun x z => Real.log (max ‖x‖ ‖z‖) - Real.log ‖x - z‖ with hk
  -- the absolute logarithmic potential of `|χ|`
  have hl : LocallyIntegrable (fun v : ℂ => |Real.log ‖v‖|) volume :=
    locallyIntegrable_iff.2 fun K hK => (locInt_log.integrableOn_isCompact hK).abs
  have hga : Continuous fun z => |χ z| := hc.abs
  have hgs : HasCompactSupport fun z => |χ z| := hs.comp_left abs_zero
  set Gp : ℂ → ℝ := fun x => ∫ z, |Real.log ‖x - z‖| * |χ z| with hGp
  have hGc : Continuous Gp := by
    have h := hgs.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hl hga
    have e : Gp = convolution (fun v : ℂ => |Real.log ‖v‖|) (fun z => |χ z|)
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
      funext x
      rw [convolution_def, hGp]
      simp only
      rw [← integral_sub_left_eq_self
        (fun t => (ContinuousLinearMap.mul ℝ ℝ) |Real.log ‖t‖| |χ (x - t)|) volume x]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp
    rw [e]; exact h
  obtain ⟨G1, hG1⟩ := (isCompact_annulus y).exists_bound_of_continuousOn hGc.continuousOn
  set Lm : ℝ := |-(y+1)| + |-y| with hLm
  have hlogmax : ∀ x ∈ annulus y, ∀ z ∈ annulus y, |Real.log (max ‖x‖ ‖z‖)| ≤ Lm := by
    intro x hx z hz
    have h1 : r0 ≤ max ‖x‖ ‖z‖ := (norm_pos_of_mem hx).trans (le_max_left _ _)
    have hx1 : ‖x‖ ≤ Real.exp (-y) := by simpa [annulus, dist_zero_right] using hx.1
    have hz1 : ‖z‖ ≤ Real.exp (-y) := by simpa [annulus, dist_zero_right] using hz.1
    have h2 : max ‖x‖ ‖z‖ ≤ Real.exp (-y) := max_le hx1 hz1
    have h3 : -(y+1) ≤ Real.log (max ‖x‖ ‖z‖) :=
      (Real.le_log_iff_exp_le (hr.trans_le h1)).2 h1
    have h4 : Real.log (max ‖x‖ ‖z‖) ≤ -y := (Real.log_le_iff_le_exp (hr.trans_le h1)).2 h2
    have hA := neg_abs_le (-(y+1))
    have hB := le_abs_self (-y)
    have hA0 := abs_nonneg (-(y+1))
    have hB0 := abs_nonneg (-y)
    rw [abs_le]
    constructor <;> rw [hLm] <;> linarith
  -- integrability of the kernel against `χ`
  have hk1 : ∀ x ∈ annulus y, Integrable fun z => k x z * χ z := by
    intro x hx
    have h1 : Integrable fun z => Real.log (max ‖x‖ ‖z‖) * χ z := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hs.mul_left
      refine Continuous.mul ?_ hc
      refine Continuous.log (continuous_const.max continuous_norm) fun z => ?_
      exact (hr.trans_le ((norm_pos_of_mem hx).trans (le_max_left _ _))).ne'
    refine (h1.sub (int_pot hc hs x)).congr (Eventually.of_forall fun z => ?_)
    simp only [hk, Pi.sub_apply]
    ring
  have hzero : ∀ z, χ z ≠ 0 → z ∈ annulus y := fun z h => radTest_mem hφs h
  set C : ℝ := Lm * (∫ z, |χ z|) + max G1 0 with hC
  have hkC : ∀ x ∈ annulus y, ∫ z, |k x z * χ z| ≤ C := by
    intro x hx
    have i1 : Integrable fun z => |χ z| := hga.integrable_of_hasCompactSupport hgs
    have i2 : Integrable fun z => |Real.log ‖x - z‖| * |χ z| :=
      (int_pot hc hs x).abs.congr (Eventually.of_forall fun z => abs_mul _ _)
    have h1 : ∀ z, |k x z * χ z| ≤ Lm * |χ z| + |Real.log ‖x - z‖| * |χ z| := by
      intro z
      by_cases hz : χ z = 0
      · simp [hz]
      rw [abs_mul, ← add_mul]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
      exact add_le_add (hlogmax x hx z (hzero z hz)) le_rfl
    refine (integral_mono (hk1 x hx).abs ((i1.const_mul Lm).add i2) h1).trans ?_
    rw [integral_add' (i1.const_mul Lm) i2, integral_const_mul]
    refine add_le_add le_rfl ?_
    exact (le_abs_self _).trans ((hG1 x hx).trans (le_max_left _ _))
  -- pointwise convergence off the real axis
  have hae : ∀ᵐ w : ℂ, w.im ≠ 0 := by
    rw [ae_iff]
    have e : {w : ℂ | ¬w.im ≠ 0}
        = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ ({0} : Set ℝ)) := by
      ext w
      simp [Complex.measurableEquivRealProd_apply]
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hcutm : ∀ n, AEStronglyMeasurable (fun w => radCut φ y n w) volume := fun n =>
    (radCut_contDiff hφ hφs y n).continuous.aestronglyMeasurable
  have hle : ∀ n z, |radCut φ y n z| ≤ |χ z| := by
    intro n z
    rw [radCut, abs_mul, ← hχ, abs_of_nonneg (cut_nonneg n z)]
    exact mul_le_of_le_one_right (abs_nonneg _) (cut_le_one n z)
  have hlim : ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n => radCut φ y n z) atTop (𝓝 (χ z)) := by
    intro z hz
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [cut_tendsto hz] with n hn
    simp [radCut, hn, hχ]
  set F : ℕ → ℂ → ℝ := fun n x => ∫ z, k x z * radCut φ y n z with hF
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    have hm : Measurable fun p : ℂ × ℂ => k p.1 p.2 * radCut φ y n p.2 := by
      refine Measurable.mul ?_ ((radCut_contDiff hφ hφs y n).continuous.measurable.comp measurable_snd)
      simp only [hk]
      fun_prop
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  have hFlim : ∀ x ∈ annulus y, Tendsto (fun n => F n x) atTop (𝓝 (∫ z, k x z * χ z)) := by
    intro x hx
    refine tendsto_integral_of_dominated_convergence (fun z => |k x z * χ z|) (fun n => ?_)
      (hk1 x hx).abs (fun n => Eventually.of_forall fun z => ?_) ?_
    · refine AEStronglyMeasurable.mul ?_ (hcutm n)
      refine Measurable.aestronglyMeasurable ?_
      simp only [hk]
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hle n z) (abs_nonneg _)
    · filter_upwards [hae] with z hz
      exact (hlim z hz).const_mul _
  have hFb : ∀ n, ∀ x ∈ annulus y, |F n x| ≤ C := by
    intro n x hx
    refine le_trans ?_ (hkC x hx)
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hk1 x hx).abs (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hle n z) (abs_nonneg _)
  have hmain : Tendsto (fun n => ∫ x, radCut φ y n x * F n x) atTop
      (𝓝 (∫ x, χ x * ∫ z, k x z * χ z)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |χ x| * C)
      (fun n => (hcutm n).mul (hFm n)) ((hga.integrable_of_hasCompactSupport hgs).mul_const C)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : χ x = 0
      · have : radCut φ y n x = 0 := by simp [radCut, ← hχ, hx]
        simp [this, hx]
      exact mul_le_mul (hle n x) (hFb n x (hzero x hx)) (abs_nonneg _) (abs_nonneg _)
    · filter_upwards [hae] with x hx
      by_cases hx0 : χ x = 0
      · have : ∀ n, radCut φ y n x = 0 := fun n => by simp [radCut, ← hχ, hx0]
        simp [this, hx0]
      exact (hlim x hx).mul (hFlim x (hzero x hx0))
  rw [show (∫ x, χ x * ∫ z, k x z * χ z) = 0 from energy_zero hφ hφs y] at hmain
  exact hmain

/-! ### The cylinder tests -/

def angle (n : ℕ) (θ : ℝ) : ℝ :=
  if θ ∈ Ioo 0 (2 * π) then
    Real.smoothTransition (((n:ℝ) + 1) ^ 2 * (1 - Real.cos θ) - 1) else 0

lemma angle_contDiff (n : ℕ) : ContDiff ℝ ∞ (angle n) := by
  set g : ℝ → ℝ := fun θ => Real.smoothTransition (((n:ℝ) + 1) ^ 2 * (1 - Real.cos θ) - 1) with hg
  have hgd : ContDiff ℝ ∞ g := by
    refine Real.smoothTransition.contDiff.comp ?_
    exact (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).sub contDiff_const
  have hz : ∀ θ, Real.cos θ = 1 → g =ᶠ[𝓝 θ] fun _ => 0 := by
    intro θ h
    have hc : Continuous fun θ : ℝ => ((n:ℝ) + 1) ^ 2 * (1 - Real.cos θ) - 1 := by fun_prop
    have h0 : ((n:ℝ) + 1) ^ 2 * (1 - Real.cos θ) - 1 < 0 := by rw [h]; norm_num
    filter_upwards [(hc.tendsto θ).eventually (Iio_mem_nhds h0)] with t ht
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  by_cases hθ : θ ∈ Ioo 0 (2 * π)
  · refine hgd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact if_pos ht
  have h0 : angle n =ᶠ[𝓝 θ] fun _ => 0 := by
    by_cases h1 : θ = 0 ∨ θ = 2 * π
    · have hcos : Real.cos θ = 1 := by
        rcases h1 with rfl | rfl <;> simp
      filter_upwards [hz θ hcos] with t ht
      unfold angle
      split_ifs
      · exact ht
      · rfl
    · rw [not_or] at h1
      have h2 : θ ∈ (Icc 0 (2 * π))ᶜ := fun h =>
        hθ ⟨lt_of_le_of_ne h.1 (Ne.symm h1.1), lt_of_le_of_ne h.2 h1.2⟩
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h2] with t ht
      exact if_neg fun h => ht (Ioo_subset_Icc_self h)
  exact contDiffAt_const.congr_of_eventuallyEq h0

def cylFun (φ : ℝ → ℝ) (y : ℝ) (n : ℕ) (z : ℂ) : ℝ := φ (z.re - y) / (2 * π) * angle n z.im

include hφ hφs in
lemma exists_cylTest (y : ℝ) (n : ℕ) :
    ∃ t : Test cylinderWindow, ∀ z, t z = cylFun φ y n z := by
  set K : Set ℂ := {z | z.re ∈ Icc y (y+1) ∧ z.im ∈ Icc 0 (2 * π)
    ∧ 1 ≤ ((n:ℝ) + 1) ^ 2 * (1 - Real.cos z.im)} with hK
  have hKc : IsClosed K := by
    have h1 : IsClosed {z : ℂ | z.re ∈ Icc y (y+1)} := isClosed_Icc.preimage Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.im ∈ Icc 0 (2 * π)} :=
      isClosed_Icc.preimage Complex.continuous_im
    have h3 : IsClosed {z : ℂ | 1 ≤ ((n:ℝ) + 1) ^ 2 * (1 - Real.cos z.im)} :=
      isClosed_le continuous_const (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hKk : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hKc ?_
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := |y| + 1 + 2 * π)).subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
    · rw [abs_le]
      exact ⟨by linarith [hz.1.1, neg_abs_le y], by linarith [hz.1.2, le_abs_self y]⟩
    · rw [abs_of_nonneg hz.2.1.1]
      exact hz.2.1.2
  have hsub : tsupport (cylFun φ y n) ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hKc
    have h1 : φ (z.re - y) ≠ 0 := fun e => hz (by simp [cylFun, e])
    have h2 : angle n z.im ≠ 0 := fun e => hz (by simp [cylFun, e])
    have h3 : z.re - y ∈ Ioo (0:ℝ) 1 := by
      by_contra c
      exact h1 (phi_zero hφs c)
    have h4 : z.im ∈ Ioo 0 (2 * π) := by
      by_contra c
      exact h2 (if_neg c)
    refine ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, Ioo_subset_Icc_self h4, ?_⟩
    by_contra c
    refine h2 ?_
    unfold angle
    rw [if_pos h4]
    exact Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 c])
  have hV : K ⊆ points cylinderWindow := by
    intro z hz
    rw [points_cyl]
    have hne : Real.cos z.im ≠ 1 := by
      intro e
      have := hz.2.2
      rw [e] at this
      norm_num at this
    refine ⟨lt_of_le_of_ne hz.2.1.1 fun e => hne (by rw [← e, Real.cos_zero]),
      lt_of_le_of_ne hz.2.1.2 fun e => hne ?_⟩
    have e' : z.im = 2 * π := e
    rw [e', Real.cos_two_pi]
  have hcd : ContDiff ℝ ∞ (cylFun φ y n) := by
    refine ContDiff.mul (ContDiff.div_const ?_ _) ((angle_contDiff n).comp Complex.imCLM.contDiff)
    exact hφ.comp (Complex.reCLM.contDiff.sub contDiff_const)
  exact ⟨⟨cylFun φ y n, hcd, hKk.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hV⟩, fun _ => rfl⟩

/-- The point of the strip above `w`, when `w` is off the positive real axis. -/
lemma exists_strip {w : ℂ} (hw : w ≠ 0) (h : w.re / ‖w‖ ≠ 1) :
    ∃ z ∈ points cylinderWindow, cylinderChart z = w := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have harg : Complex.arg w ≠ 0 := by
    intro e
    refine h ?_
    have h1 := Complex.norm_mul_cos_arg w
    rw [e, Real.cos_zero, mul_one] at h1
    rw [← h1, div_self h0.ne']
  set t : ℝ := if Complex.arg w < 0 then -Complex.arg w else 2 * π - Complex.arg w with ht
  have htm : t ∈ Ioo 0 (2 * π) := by
    have hlo := Complex.neg_pi_lt_arg w
    have hhi := Complex.arg_le_pi w
    have hp := Real.pi_pos
    rw [ht]
    split_ifs with c
    · exact ⟨by linarith, by linarith⟩
    · have : 0 < Complex.arg w := lt_of_le_of_ne (not_lt.1 c) (Ne.symm harg)
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨-Real.log ‖w‖, t⟩, ?_, ?_⟩
  · rw [points_cyl]
    exact htm
  · unfold cylinderChart
    have e : -(⟨-Real.log ‖w‖, t⟩ : ℂ) = (Real.log ‖w‖ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have e2 : Complex.exp (((-t : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      rw [ht]
      split_ifs
      · rw [neg_neg]
      · have : (((-(2 * π - Complex.arg w)) : ℝ) : ℂ) * Complex.I
            = (Complex.arg w : ℂ) * Complex.I - 2 * π * Complex.I := by
          push_cast
          ring
        rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [e, Complex.exp_add, e2, ← Complex.ofReal_exp, Real.exp_log h0]
    exact Complex.norm_mul_exp_arg_mul_I w

/-- On the strip the cylinder test is the pullback of the cut radial test. -/
lemma cyl_value (y : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ points cylinderWindow) :
    radCut φ y n (cylinderChart z) * ‖deriv cylinderChart z‖ ^ 2 = cylFun φ y n z := by
  rw [points_cyl] at hz
  have hz' : z.im ∈ Ioo 0 (2 * π) := hz
  have hd : deriv cylinderChart z = -cylinderChart z := by
    have h : HasDerivAt cylinderChart (-cylinderChart z) z := by
      have h1 : HasDerivAt (fun x : ℂ => Complex.exp (-x)) (Complex.exp (-z) * (-1)) z :=
        ((hasDerivAt_id z).neg).cexp
      rw [mul_neg_one] at h1
      exact h1
    exact h.deriv
  have hcos : (cylinderChart z).re / ‖cylinderChart z‖ = Real.cos z.im := by
    rw [norm_chart]
    unfold cylinderChart
    rw [Complex.exp_re]
    simp only [Complex.neg_re, Complex.neg_im, Real.cos_neg]
    rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  rw [hd, norm_neg]
  unfold radCut radTest cut cylFun angle
  rw [if_pos hz', hcos, norm_chart, Real.log_exp, neg_neg]
  have h0 : Real.exp (-z.re) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-! ### The integral of the axis part -/

include hφ hφs in
lemma integral_fa (Q : ℝ) (a : C(ℝ, ℝ)) (y : ℝ) (hint : ∫ v, φ v = 1) :
    ∫ w, fa Q a w * radTest φ y w
      = smoothedAxis φ a y + Q * (y + ∫ v, v * φ v) := by
  set g : ℝ → ℝ := fun s => (Q * s + a s) * φ (s - y) with hg
  set f : ℝ → ℝ := fun r => (-Q * Real.log r + a (-Real.log r))
    * (φ (-Real.log r - y) / (2 * π * r ^ 2)) with hf
  have h1 : ∫ w, fa Q a w * radTest φ y w = ∫ w : ℂ, f ‖w‖ := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [fa, radTest, hf]
  have h2 : ∫ w : ℂ, f ‖w‖ = 2 * π * ∫ r in Ioi (0:ℝ), r * f r := by
    rw [integral_fun_norm_addHaar volume f, Complex.finrank_real_complex, measureReal_def,
      Complex.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi,
      Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h3 : ∫ r in Ioi (0:ℝ), r * f r = (2 * π)⁻¹ * ∫ s, g s := by
    have himg : (fun s => Real.exp (-s)) '' univ = Ioi (0:ℝ) := by
      rw [image_univ]
      ext r
      constructor
      · rintro ⟨s, rfl⟩
        exact Real.exp_pos _
      · intro hr
        exact ⟨-Real.log r, by simp [Real.exp_log (mem_Ioi.1 hr)]⟩
    have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := fun s => Real.exp (-s))
      (f' := fun s => -Real.exp (-s)) MeasurableSet.univ
      (fun s _ => (by simpa using (hasDerivAt_neg s).exp :
        HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s).hasDerivWithinAt)
      (fun s _ t _ e => neg_injective (Real.exp_injective e)) (fun r => r * f r)
    rw [himg, setIntegral_univ] at h
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, hf, hg, Real.log_exp, neg_neg,
      neg_mul_neg]
    have h0 : Real.exp (-s) ≠ 0 := Real.exp_ne_zero _
    field_simp
  have h4 : ∫ s, g s = ∫ v, (Q * (v + y) + a (v + y)) * φ v := by
    rw [← integral_add_right_eq_self g y]
    simp only [hg, add_sub_cancel_right]
  have hφc : HasCompactSupport φ := by
    refine (isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport _) ?_
    exact hφs.trans Ioo_subset_Icc_self
  have i1 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have i2 : Integrable fun v => v * φ v :=
    (continuous_id.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have i3 : Integrable fun v => φ v * a (y + v) :=
    (hφ.continuous.mul (a.continuous.comp (continuous_const.add continuous_id))
      ).integrable_of_hasCompactSupport hφc.mul_right
  have h5 : ∫ v, (Q * (v + y) + a (v + y)) * φ v
      = (∫ v, φ v * a (y + v)) + Q * (y + ∫ v, v * φ v) := by
    have e : (fun v => (Q * (v + y) + a (v + y)) * φ v)
        = fun v => φ v * a (y + v) + (Q * (v * φ v) + Q * y * φ v) := by
      funext v
      rw [add_comm v y]
      ring
    have i4 : Integrable fun v => Q * (v * φ v) + Q * y * φ v :=
      (i2.const_mul Q).add (i1.const_mul (Q * y))
    rw [e, integral_add i3 i4,
      integral_add (i2.const_mul Q) (i1.const_mul (Q * y)), integral_const_mul,
      integral_const_mul, hint]
    ring
  have h6 : ∫ v, φ v * a (y + v) = smoothedAxis φ a y := by
    unfold smoothedAxis
    rw [intervalIntegral.integral_of_le zero_le_one]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
    rw [phi_zero hφs fun h => hv (Ioo_subset_Ioc_self h), zero_mul]
  rw [h1, h2, h3, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, h4, h5, h6]

/-! ### The radial reading -/

include hφ hφs in
/-- On the thin cone the plane field read by the radial test at height `y` is the smoothed axis
plus the drift. -/
theorem ae_radial_reading {γ W : ℝ} {P : Measure (C(ℝ, ℝ) × PlaneField)} (hP : thinCone γ W P)
    (hint : ∫ v, φ v = 1) (y : ℝ) :
    ∀ᵐ a ∂P, a.2 (radT hφ hφs y)
      = smoothedAxis φ a.1 y + quantumQ γ * (y + ∫ v, v * φ v) := by
  classical
  set Q := quantumQ γ with hQ
  set V := cylinderWindow with hVd
  obtain ⟨B, X0, Glat, -, -, ⟨hGp, hGl⟩, hsob, -, hcoup, -⟩ := hP
  set b : C(ℝ, ℝ) → ℂ → ℝ := fun a z => -Q * z.re - a z.re with hb
  set F : C(ℝ, ℝ) × PlaneField → C(ℝ, ℝ) × Fld V :=
    fun a => (a.1, pullAdd V cylinderChart (b a.1) a.2) with hF
  have hmapG : (P.map F).map Prod.snd = Glat := hcoup.2
  -- the push-forward map is measurable, since the pushed tests do not depend on the drift
  have hder0 : ∀ z : ℂ, ‖deriv cylinderChart z‖ ^ 2 ≠ 0 := by
    intro z
    have hd : HasDerivAt cylinderChart (-cylinderChart z) z := by
      have h1 : HasDerivAt (fun x : ℂ => Complex.exp (-x)) (Complex.exp (-z) * (-1)) z :=
        ((hasDerivAt_id z).neg).cexp
      rw [mul_neg_one] at h1
      exact h1
    rw [hd.deriv, norm_neg, norm_chart]
    exact pow_ne_zero _ (Real.exp_ne_zero _)
  have hbc : ∀ a : C(ℝ, ℝ), ContinuousOn (b a) (points V) := fun a =>
    ((continuous_const.mul Complex.continuous_re).sub
      (a.continuous.comp Complex.continuous_re)).continuousOn
  have hform : ∀ (a : C(ℝ, ℝ)) (h : DistC) (ψ : Test V),
      ∃ T : Test V → PlaneTest, (∀ ψ', tsupport (T ψ' : ℂ → ℝ) ⊆ cylinderChart '' points V) ∧
        (∀ ψ', ∀ z ∈ points V, T ψ' (cylinderChart z) * ‖deriv cylinderChart z‖ ^ 2 = ψ' z) ∧
        pullAdd V cylinderChart (b a) h ψ = h (T ψ) + ∫ z, b a z * ψ z := by
    intro a h ψ
    obtain ⟨T, hTs, hTa, -, hTv⟩ :=
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := V) (f := cylinderChart)
        (b := b a) diff_chart.differentiableOn inj_chart (fun _ _ => trivial) (hbc a)
    exact ⟨T, hTs, hTv, hTa h ψ⟩
  have hFm : Measurable F := by
    refine measurable_fst.prodMk (measurable_comap_iff.2 (measurable_pi_iff.2 fun ψ => ?_))
    obtain ⟨T, hTs, hTv, -⟩ := hform 0 0 ψ
    have e : ∀ a : C(ℝ, ℝ) × PlaneField, pullAdd V cylinderChart (b a.1) a.2 ψ
        = a.2 (T ψ) + ∫ z, b a.1 z * ψ z := by
      intro a
      obtain ⟨T', hTs', hTv', h⟩ := hform a.1 a.2 ψ
      have : T' ψ = T ψ := by
        refine TestFunction.ext fun w => ?_
        by_cases hw : w ∈ cylinderChart '' points V
        · obtain ⟨z, hz, rfl⟩ := hw
          exact mul_right_cancel₀ (hder0 z) ((hTv' ψ z hz).trans (hTv ψ z hz).symm)
        · rw [image_eq_zero_of_notMem_tsupport fun c => hw (hTs' ψ c),
            image_eq_zero_of_notMem_tsupport fun c => hw (hTs ψ c)]
      rw [h, this]
    show Measurable fun a : C(ℝ, ℝ) × PlaneField => pullAdd V cylinderChart (b a.1) a.2 ψ
    rw [funext e]
    refine ((measurable_distOn_apply _).comp measurable_snd).add ?_
    have h1 : Continuous fun p : C(ℝ, ℝ) × ℂ => b p.1 p.2 * ψ p.2 := by
      refine Continuous.mul ?_ (ψ.contDiff.continuous.comp continuous_snd)
      exact (continuous_const.mul (Complex.continuous_re.comp continuous_snd)).sub
        (continuous_eval.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd)))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.comp measurable_fst
  have hFae : AEMeasurable F P := hFm.aemeasurable
  have hGmap : P.map (fun a => (F a).2) = Glat := by
    rw [← hmapG, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hFae]
    rfl
  have hHae : AEMeasurable (fun a => (F a).2) P := hFae.snd
  have hPp : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h : (P.map fun a => (F a).2) univ = 1 := by rw [hGmap]; exact measure_univ
    rwa [Measure.map_apply_of_aemeasurable hHae MeasurableSet.univ, preimage_univ] at h
  -- the cylinder tests and their images in the plane
  choose t ht using fun n => exists_cylTest hφ hφs y n
  have hrule : ∀ (a : C(ℝ, ℝ)) (n : ℕ), (∀ h : DistC,
        pullAdd V cylinderChart (b a) h (t n) = h (cutT hφ hφs y n) + ∫ z, b a z * t n z) ∧
      ∀ g : ℂ → ℝ, ∫ w, g w * radCut φ y n w = ∫ z, g (cylinderChart z) * t n z := by
    intro a n
    obtain ⟨Pt, hPs, hPa, hPi, hPv⟩ :=
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := V) (f := cylinderChart)
        (b := b a) diff_chart.differentiableOn inj_chart (fun _ _ => trivial) (hbc a)
    have e : Pt (t n) = cutT hφ hφs y n := by
      refine TestFunction.ext fun w => ?_
      show Pt (t n) w = radCut φ y n w
      by_cases hw : w ∈ cylinderChart '' points V
      · obtain ⟨z, hz, rfl⟩ := hw
        have h1 := hPv (t n) z hz
        have h2 := cyl_value (φ := φ) y n hz
        rw [ht] at h1
        exact mul_right_cancel₀ (hder0 z) (h1.trans h2.symm)
      · have h1 : Pt (t n) w = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hw (hPs (t n) h)
        have h2 : radCut φ y n w = 0 := by
          by_contra c
          refine hw ?_
          have hz : radTest φ y w ≠ 0 := fun e => c (by simp [radCut, e])
          have hw0 := ne_of_mem (radTest_mem hφs hz)
          have hq : w.re / ‖w‖ ≠ 1 := by
            intro e
            refine c ?_
            have : cut n w = 0 := by
              unfold cut
              rw [e]
              exact Real.smoothTransition.zero_of_nonpos (by norm_num)
            simp [radCut, this]
          obtain ⟨z, hz, hzw⟩ := exists_strip hw0 hq
          exact ⟨z, hz, hzw⟩
        rw [h1, h2]
    refine ⟨fun h => ?_, fun g => ?_⟩
    · rw [hPa, e]
    · have h := hPi g (t n)
      rw [e] at h
      exact h
  -- the variance
  set v : ℕ → ℝ := fun n => ∫ z, ∫ w, lateralKernel fullTurn true z w * t n z * t n w with hv
  have hvar : ∀ n, v n = ∫ x, radCut φ y n x
      * ∫ z, (Real.log (max ‖x‖ ‖z‖) - Real.log ‖x - z‖) * radCut φ y n z := by
    intro n
    have hPint := (hrule 0 n).2
    set R : ℂ → ℝ := fun x => ∫ z, (Real.log (max ‖x‖ ‖z‖) - Real.log ‖x - z‖) * radCut φ y n z
      with hR
    have h2 : ∫ x, radCut φ y n x * R x = ∫ z, R (cylinderChart z) * t n z := by
      rw [← hPint]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [h2, hv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : t n z = 0
    · simp [hz]
    have hzV : z ∈ points cylinderWindow := (t n).tsupport_subset (subset_tsupport _ hz)
    have h3 : R (cylinderChart z) = ∫ w,
        (Real.log (max ‖cylinderChart z‖ ‖cylinderChart w‖)
          - Real.log ‖cylinderChart z - cylinderChart w‖) * t n w :=
      hPint fun x => Real.log (max ‖cylinderChart z‖ ‖x‖) - Real.log ‖cylinderChart z - x‖
    rw [h3, ← integral_mul_const]
    have hne : ∀ᵐ w : ℂ, w ≠ z := by simp [ae_iff]
    refine integral_congr_ae ?_
    filter_upwards [hne] with w hw
    by_cases hw0 : t n w = 0
    · simp [hw0]
    have hwV : w ∈ points cylinderWindow := (t n).tsupport_subset (subset_tsupport _ hw0)
    rw [kernel_chart fun e => hw (inj_chart hzV hwV e).symm]
    ring
  have hv0 : Tendsto v atTop (𝓝 0) := by
    rw [show v = _ from funext hvar]
    exact energy_tendsto hφ hφs y
  -- the difference of the field and the axis part
  set D : C(ℝ, ℝ) × PlaneField → ℝ := fun a =>
    a.2 (radT hφ hφs y) - (smoothedAxis φ a.1 y + Q * (y + ∫ v, v * φ v)) with hD
  have hDm : Measurable D := by
    have h1 : Measurable fun a : C(ℝ, ℝ) × PlaneField => a.2 (radT hφ hφs y) :=
      (measurable_distOn_apply _).comp measurable_snd
    have h2 : Continuous fun a : C(ℝ, ℝ) => smoothedAxis φ a y := by
      unfold smoothedAxis
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      refine (hφ.continuous.comp continuous_snd).mul ?_
      exact continuous_eval.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
    exact h1.sub ((h2.measurable.comp measurable_fst).add_const _)
  -- a.e. convergence of the cylinder readings
  have hconv : ∀ᵐ a ∂P, Tendsto (fun n => (F a).2 (t n)) atTop (𝓝 (D a)) := by
    filter_upwards [hsob] with a ha
    have hfield : Tendsto (fun n => a.2 (cutT hφ hφs y n)) atTop (𝓝 (a.2 (radT hφ hφs y))) := by
      have hAU : annulus y ⊆ points U0 := by
        rw [points_U0]
        exact fun w hw => ne_of_mem hw
      obtain ⟨C, hC, hCb⟩ := ha (annulus y) hAU (isCompact_annulus y)
      have hbound : ∀ n, (a.2 (radT hφ hφs y) - a.2 (cutT hφ hφs y n)) ^ 2
          ≤ C * IGBlueprint.sobolevSq (1/8) (fun w => radTest φ y w - radCut φ y n w) := by
        intro n
        set d : TestC := radT hφ hφs y - cutT hφ hφs y n with hd
        have hds : tsupport d ⊆ annulus y := by
          refine closure_minimal (fun w hw => ?_) (isCompact_annulus y).isClosed
          by_contra c
          have h1 : radTest φ y w = 0 := by
            by_contra c'
            exact c (radTest_mem hφs c')
          refine hw ?_
          show radTest φ y w - radCut φ y n w = 0
          simp [radCut, h1]
        set d0 : Test U0 := ⟨d, d.contDiff, d.hasCompactSupport, hds.trans hAU⟩ with hd0
        have htop : U0 ≤ (⊤ : Window) := le_top
        have e : asTest ⊤ d0 = d :=
          TestFunction.ext fun z => IGBlueprint.Lib.N4_7.asTest_apply htop d0 z
        have h : (restrictField U0 a.2 d0) ^ 2 ≤ C * IGBlueprint.sobolevSq (1/8) ⇑d0 :=
          hCb d0 hds
        rw [IGBlueprint.Lib.N4_7.restrictField_apply htop, e, hd, map_sub] at h
        exact h
      have h1 : Tendsto (fun n => (a.2 (radT hφ hφs y) - a.2 (cutT hφ hφs y n)) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => sq_nonneg _) hbound ?_
        simpa using (sob_cut_tendsto hφ hφs y).const_mul C
      have h2 : Tendsto (fun n => a.2 (radT hφ hφs y) - a.2 (cutT hφ hφs y n)) atTop (𝓝 0) := by
        have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
        rw [Real.sqrt_zero] at h3
        refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h3.congr fun n => ?_)
        exact Real.sqrt_sq_eq_abs _
      have h4 := h2.const_sub (a.2 (radT hφ hφs y))
      simpa using h4
    have haxis : Tendsto (fun n => ∫ w, fa Q a.1 w * radCut φ y n w) atTop
        (𝓝 (∫ w, fa Q a.1 w * radTest φ y w)) := by
      have hfa : ContinuousOn (fa Q a.1) {w : ℂ | w ≠ 0} := by
        intro w hw
        have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
        have hlog : ContinuousAt (fun w : ℂ => Real.log ‖w‖) w := continuous_norm.continuousAt.log h0
        exact ((continuousAt_const.mul hlog).add
          (a.1.continuous.continuousAt.comp hlog.neg)).continuousWithinAt
      have hbd : Integrable fun w => |fa Q a.1 w * radTest φ y w| := by
        have hcA : ContinuousOn (fun w => fa Q a.1 w * radTest φ y w) (annulus y) :=
          (hfa.mono fun w hw => ne_of_mem hw).mul
            (radTest_contDiff hφ hφs y).continuous.continuousOn
        have hi : IntegrableOn (fun w => fa Q a.1 w * radTest φ y w) (annulus y) volume :=
          hcA.integrableOn_compact (isCompact_annulus y)
        refine (hi.integrable_of_forall_notMem_eq_zero fun w hw => ?_).abs
        have : radTest φ y w = 0 := by
          by_contra c
          exact hw (radTest_mem hφs c)
        rw [this, mul_zero]
      have hfam : Measurable (fa Q a.1) := by
        unfold fa
        have := a.1.continuous.measurable
        fun_prop
      refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hbd
        (fun n => Eventually.of_forall fun w => ?_) ?_
      · exact (hfam.mul (radCut_contDiff hφ hφs y n).continuous.measurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [radCut, abs_mul, abs_of_nonneg (cut_nonneg n w)]
        exact mul_le_of_le_one_right (abs_nonneg _) (cut_le_one n w)
      · have hae : ∀ᵐ w : ℂ, w.im ≠ 0 := by
          rw [ae_iff]
          have e : {w : ℂ | ¬w.im ≠ 0}
              = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ ({0} : Set ℝ)) := by
            ext w
            simp [Complex.measurableEquivRealProd_apply]
          rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
            (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
            Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
        filter_upwards [hae] with w hw
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [cut_tendsto hw] with n hn
        simp [radCut, hn]
    have hsum := hfield.sub haxis
    rw [integral_fa hφ hφs Q a.1 y hint] at hsum
    refine hsum.congr fun n => ?_
    have h1 := (hrule a.1 n).1 a.2
    have h2 := (hrule a.1 n).2 (fa Q a.1)
    have e : ∫ z, b a.1 z * t n z = -∫ w, fa Q a.1 w * radCut φ y n w := by
      rw [h2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hb, fa_chart]
      ring
    show _ = pullAdd V cylinderChart (b a.1) a.2 (t n)
    rw [h1, e, sub_eq_add_neg]
  -- the characteristic function of the difference is one
  have hchar : ∀ s : ℝ, ∫ a, Complex.exp ((s:ℂ) * (D a : ℂ) * Complex.I) ∂P = 1 := by
    intro s
    have h1 : ∀ n, ∫ a, Complex.exp ((s:ℂ) * (((F a).2 (t n) : ℝ) : ℂ) * Complex.I) ∂P
        = Complex.exp (-((s ^ 2 * v n : ℝ) : ℂ) / 2) := by
      intro n
      have h := hGl (s • t n)
      have hm : Measurable fun H : Fld V => cis (H (s • t n)) := by
        have : Continuous cis := by unfold cis; fun_prop
        exact this.measurable.comp (measurable_distOn_apply _)
      rw [← hGmap, integral_map hHae hm.aestronglyMeasurable] at h
      have e1 : ∀ a, cis ((F a).2 (s • t n))
          = Complex.exp ((s:ℂ) * (((F a).2 (t n) : ℝ) : ℂ) * Complex.I) := by
        intro a
        rw [map_smul]
        simp [cis]
      have e2 : ∫ z, ∫ w, lateralKernel fullTurn true z w * (s • t n) z * (s • t n) w
          = s ^ 2 * v n := by
        rw [hv]
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        show lateralKernel fullTurn true z w * (s * t n z) * (s * t n w)
          = s ^ 2 * (lateralKernel fullTurn true z w * t n z * t n w)
        ring
      rw [integral_congr_ae (Eventually.of_forall e1), e2] at h
      rw [h]
      unfold charGaussian
      congr 1
      push_cast
      ring
    have h2 : Tendsto (fun n => ∫ a, Complex.exp ((s:ℂ) * (((F a).2 (t n) : ℝ) : ℂ) * Complex.I) ∂P)
        atTop (𝓝 (∫ a, Complex.exp ((s:ℂ) * (D a : ℂ) * Complex.I) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
        (integrable_const _) (fun n => Eventually.of_forall fun a => ?_) ?_
      · have h3 : AEMeasurable (fun a => (F a).2 (t n)) P :=
          (measurable_distOn_apply (t n)).comp_aemeasurable hHae
        exact (Complex.measurable_exp.comp_aemeasurable
          (((Complex.measurable_ofReal.comp_aemeasurable h3).const_mul _).mul_const _)
          ).aestronglyMeasurable
      · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
      · filter_upwards [hconv] with a ha
        have hc : Continuous fun x : ℝ => Complex.exp ((s:ℂ) * (x : ℂ) * Complex.I) := by fun_prop
        exact (hc.tendsto _).comp ha
    have h4 : Tendsto (fun n => Complex.exp (-((s ^ 2 * v n : ℝ) : ℂ) / 2)) atTop (𝓝 1) := by
      have hc : Continuous fun x : ℝ => Complex.exp (-((s ^ 2 * x : ℝ) : ℂ) / 2) := by fun_prop
      have h := (hc.tendsto 0).comp hv0
      rw [Function.comp_def] at h
      simpa using h
    exact tendsto_nhds_unique (h2.congr h1) h4
  have hlaw : P.map D = Measure.dirac 0 := by
    have : IsProbabilityMeasure (P.map D) := (Measure.isProbabilityMeasure_map_iff hDm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun ?_
    funext s
    rw [charFun_apply_real, charFun_apply_real, integral_map hDm.aemeasurable (by fun_prop),
      hchar s, integral_dirac]
    simp
  have h0 : ∀ᵐ x ∂P.map D, x = 0 := by
    rw [hlaw, ae_dirac_eq]
    exact rfl
  filter_upwards [ae_of_ae_map hDm.aemeasurable h0] with a ha
  exact sub_eq_zero.1 ha

end

end IGBlueprint.N765
