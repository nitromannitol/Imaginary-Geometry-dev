import MoT.S03A1BW
import MoT.S03A1BX

/-!
# A1b, part Y: the circle averages exist, almost surely, at every fixed centre and radius

`circ_ae`: for the covariance `-log|z-w| - σ log|z-w̄| + g` (`σ = 0`, or the centre is real) and every closed disk in `U`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CirclePatch
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

variable {U : Window} {g : ℂ → ℂ → ℝ} {σ : ℝ}

theorem scaledBump_scale {t ε : ℝ} (hε : 0 < ε) (u : ℂ) : scaledBump (t * ε) (ε • u) = ε⁻¹ ^ 2 * scaledBump t u := by
  have h : (ε • u) / ((t * ε : ℝ) : ℂ) = u / (t : ℂ) := by
    rw [Complex.real_smul]; push_cast
    rw [mul_comm (t : ℂ), mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hε.ne')]
  unfold scaledBump
  rw [h, mul_pow, ← mul_assoc, inv_pow, mul_comm (ε ^ 2)⁻¹, div_mul_eq_div_div, div_eq_mul_inv]

/-- A mollified circle is a scaled mollified unit circle. -/
theorem circ_scale (t s : ℝ) (x : ℂ) : circleKernel (t * Real.exp (-s)) (x, Real.exp (-s)) = atScale (ck t) x s := by
  have he := Real.exp_pos (-s)
  have h1 : Real.exp s = (Real.exp (-s))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [atScale_eq]
  funext w
  have h2 : Real.exp (-s) • Real.exp s • (w - x) = w - x := by
    rw [smul_smul, h1, mul_inv_cancel₀ he.ne', one_smul]
  unfold ck circleKernel Real.circleAverage
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (Real.exp s ^ 2), mul_assoc, ← intervalIntegral.integral_const_mul (Real.exp s ^ 2)]
  refine congrArg _ ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h3 : w - circleMap x (Real.exp (-s)) θ = Real.exp (-s) • (Real.exp s • (w - x) - circleMap 0 1 θ) := by
    rw [smul_sub, h2]
    simp only [circleMap, Complex.real_smul]; push_cast; ring
  beta_reduce
  rw [h3, scaledBump_scale he, ← h1]

/-- The literal circle test. -/
theorem circ_test {x : ℂ} {s : ℝ} (n : ℕ) :
    circleTest (U := U) x (Real.exp (-s)) n = asTest U (atScale (ck (Real.exp s * ((n : ℝ) + 1)⁻¹)) x s) := by
  rw [← circ_scale]
  have : Real.exp s * ((n : ℝ) + 1)⁻¹ * Real.exp (-s) = ((n : ℝ) + 1)⁻¹ := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [this]; rfl

theorem ck_ev {s a₀ : ℝ} (ha₀ : 0 < a₀) : ∀ᶠ n : ℕ in atTop, Real.exp s * ((n : ℝ) + 1)⁻¹ ≤ a₀ := by
  have := scales_limit.const_mul (Real.exp s)
  rw [mul_zero] at this
  filter_upwards [this.eventually (gt_mem_nhds ha₀)] with n hn using hn.le

theorem ck_seq_pos (s : ℝ) (n : ℕ) : 0 < Real.exp s * ((n : ℝ) + 1)⁻¹ := by positivity

theorem ck_scale_ts {a : ℝ} (ha : 0 < a) (x : ℂ) (s : ℝ) : tsupport (atScale (ck a) x s) ⊆ Metric.closedBall x (Real.exp (-s) * (1 + a)) := by
  intro w hw
  have h1 := mem_closedBall_zero_iff.1 (ck_tsupport ha (tsupport_atScale _ _ _ hw))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le] at h1
  rw [mem_closedBall_iff_norm, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos s)]; linarith

theorem ck_coe {a : ℝ} (ha : 0 < a) {x : ℂ} {s : ℝ} (hU : Metric.closedBall x (Real.exp (-s) * (1 + a)) ⊆ points U) :
    (asTest U (atScale (ck a) x s) : ℂ → ℝ) = atScale (ck a) x s := by
  refine asTest_co ?_ ?_ ((ck_scale_ts ha x s).trans hU)
  · rw [atScale_eq]
    exact contDiff_const.mul ((ck_smooth ha).comp ((contDiff_id.sub contDiff_const).const_smul (Real.exp s)))
  · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (ck_scale_ts ha x s)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}

theorem lint_exp (hg : Cts U g) (H : IsGauss U (lk σ g) P h) (hm : Measurable h) (φ : Test U) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * h ω φ)) ∂P = ENNReal.ofReal (Real.exp (t ^ 2 * pair (lk σ (sy U g)) φ φ / 2)) := by
  have e : ∀ ω, ENNReal.ofReal (Real.exp (t * h ω φ)) =
      ENNReal.ofReal (Real.exp (t ^ 2 * pair (lk σ (sy U g)) φ φ / 2)) * ‖wick (Yp t h) P φ ω‖ₑ := fun ω => by
    rw [← ofReal_norm, Real.norm_of_nonneg (wick_pos _ _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    unfold wick
    rw [covK_Yp hg H, ← Real.exp_add]
    unfold Yp; congr 2; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_wick hg H hm, mul_one]

theorem quantum_eq {h : Fld U} {x : ℂ} {r v : ℝ} (hr : 0 < r) (hU : Metric.closedBall x r ⊆ points U)
    (H : Tendsto (fun n => h (circleTest (U := U) x r n)) atTop (𝓝 v)) : quantumCircle h x r = v := by
  refine scalarLimit_eq (H.congr' ?_)
  filter_upwards [Lib.N76_1Fin.eventually_ball hr hU] with n hn
  unfold circleTerm
  exact (ite_eq_left ⟨hr, hn⟩).symm

/-- **The circle averages exist**, for a fixed closed disk in `U`, almost surely. -/
theorem circ_ae (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hg : LipOn2 g (points U)) (H : IsGauss U (lk σ g) P h) (hm : Measurable h)
    {x : ℂ} (hx : σ = 0 ∨ star x = x) {r : ℝ} (hr : 0 < r) (hU : Metric.closedBall x r ⊆ points U) :
    ∀ᵐ ω ∂P, Tendsto (fun n => h ω (circleTest (U := U) x r n)) atTop (𝓝 (quantumCircle (h ω) x r)) := by
  have := H.prob
  suffices ∀ᵐ ω ∂P, ∃ v, Tendsto (fun n => h ω (circleTest (U := U) x r n)) atTop (𝓝 v) by
    filter_upwards [this] with ω ⟨v, hv⟩
    rwa [quantum_eq hr hU hv]
  obtain ⟨s, rfl⟩ : ∃ s, r = Real.exp (-s) := ⟨-Real.log r, by rw [neg_neg, Real.exp_log hr]⟩
  obtain ⟨a₀, ha₀, ha₀1, hU'⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ Metric.closedBall x (Real.exp (-s) * (1 + a₀)) ⊆ points U := by
    obtain ⟨n, hn⟩ := (Lib.N76_1Fin.eventually_ball hr hU).exists
    refine ⟨min 1 (Real.exp s * ((n : ℝ) + 1)⁻¹), lt_min one_pos (ck_seq_pos s n), min_le_left _ _, (Metric.closedBall_subset_closedBall ?_).trans hn⟩
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 (Real.exp s * ((n : ℝ) + 1)⁻¹)) hr.le
    have h3 : Real.exp (-s) * (Real.exp s * ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [mul_add, mul_one]; linarith
  obtain ⟨c, C, hC, hc⟩ := ck_pair h0 h1 hg hx ha₀1 hU'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ck_ev (s := s) ha₀)
  set T : ℕ → Test U := fun n => circleTest (U := U) x (Real.exp (-s)) (n + N) with hT
  set A : ℕ → ℝ := fun n => Real.exp s * (((n + N : ℕ) : ℝ) + 1)⁻¹ with hA
  have hA0 : ∀ n, 0 < A n := fun n => ck_seq_pos s _
  have hA1 : ∀ n, A n ≤ a₀ := fun n => hN _ (Nat.le_add_left _ _)
  have hTe : ∀ n, (T n : ℂ → ℝ) = atScale (ck (A n)) x s := fun n => by
    rw [hT]; beta_reduce
    rw [circ_test]
    refine ck_coe (hA0 n) ((Metric.closedBall_subset_closedBall ?_).trans hU')
    exact mul_le_mul_of_nonneg_left (by linarith [hA1 n]) hr.le
  have hp := fun n m => hc (A n) (A m) (hA0 n) (hA1 n) (hA0 m) (hA1 m) (T n) (T m) (hTe n) (hTe m)
  have key : ∀ᵐ ω ∂P, ∃ v, Tendsto (fun n => h ω (T n)) atTop (𝓝 v) := by
    refine ae_conv (C := 8 * C * Real.exp s + 1) (fun n => (measurable_eval _).comp hm) (by positivity) fun n m hnm t ht => ?_
    have e : ∀ ω, t * (h ω (T m) - h ω (T n)) = t * h ω (T m - T n) := fun ω => by rw [map_sub]
    simp only [e]
    rw [lint_exp hg.cont H hm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pair_sub_sub (ker_lk hg.cont σ)]
    have p1 := abs_le.1 (hp m m); have p2 := abs_le.1 (hp m n); have p3 := abs_le.1 (hp n n)
    have hmn : A m ≤ A n := by
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (Real.exp_pos s).le
      have : ((n + N : ℕ) : ℝ) ≤ ((m + N : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      linarith
    have hAn : A n ≤ Real.exp s * ((n : ℝ) + 1)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (Real.exp_pos s).le
      push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have q1 := mul_le_mul_of_nonneg_left hmn hC
    have q2 := mul_le_mul_of_nonneg_left hAn hC
    set V := (8 * C * Real.exp s + 1) * ((n : ℝ) + 1)⁻¹ with hV
    have hn1 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hV0 : 0 < V := by positivity
    have hle : pair (lk σ (sy U g)) (T m) (T m) - 2 * pair (lk σ (sy U g)) (T m) (T n) + pair (lk σ (sy U g)) (T n) (T n) ≤ V := by
      rw [hV]; nlinarith [p1.2, p2.1, p3.2]
    rw [ht]
    have h5 : V⁻¹ * (pair (lk σ (sy U g)) (T m) (T m) - 2 * pair (lk σ (sy U g)) (T m) (T n) + pair (lk σ (sy U g)) (T n) (T n)) ≤ 1 := by
      rw [inv_mul_le_iff₀ hV0, mul_one]; exact hle
    refine (Real.exp_le_exp.2 (by linarith : _ ≤ (1 : ℝ))).trans ?_
    linarith [Real.exp_one_lt_d9]
  filter_upwards [key] with ω ⟨v, hv⟩ using ⟨v, (tendsto_add_atTop_iff_nat N).1 hv⟩

end MoT.S03A1B
