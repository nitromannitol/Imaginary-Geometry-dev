import Mathlib
import MoT.SrfMeas

/-!
# A1b, part E: logarithmic potentials of profiles

A *profile* `Prof B φ` is a continuous probability density on the ball of radius 10 with potentials bounded by `B`. The mutual
energy of two profiles at scale `ε` around `t`, `u` is `log (1/ε) - Lam φ ψ ((t-u)/ε)`, and `Lam φ ψ v` is bounded near `0` and
`log |v| + O(1/|v|)` far away.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

/-- The logarithmic potential. -/
def lp (ψ : ℂ → ℝ) (x : ℂ) : ℝ := ∫ w, Real.log ‖x - w‖ * ψ w

/-- `∬ log |v + z - w| φ(z) ψ(w)`. -/
def Lam (φ ψ : ℂ → ℝ) (v : ℂ) : ℝ := ∫ z, φ z * lp ψ (v + z)

structure Dns (φ : ℂ → ℝ) : Prop where
  cont : Continuous φ
  nonneg : ∀ z, 0 ≤ φ z
  mass : ∫ z, φ z = 1
  supp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ 10

structure Prof (B : ℝ) (φ : ℂ → ℝ) : Prop extends Dns φ where
  pot : ∀ x : ℂ, ‖x‖ ≤ 100 → ∫ w, |Real.log ‖x - w‖| * φ w ≤ B

variable {φ ψ : ℂ → ℝ} {B : ℝ}

theorem Dns.comp (h : Dns φ) : HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 10) fun z hz => by
    by_contra hn; exact hz (mem_closedBall_zero_iff.2 (h.supp z hn))

theorem Dns.int (h : Dns φ) : Integrable φ := h.cont.integrable_of_hasCompactSupport h.comp

theorem Dns.star (h : Dns φ) : Dns fun z => φ (star z) := by
  refine ⟨h.cont.comp continuous_star, fun z => h.nonneg _, ?_, fun z hz => by rw [← norm_star]; exact h.supp _ hz⟩
  rw [← h.mass]
  exact (Complex.conjLIE.measurePreserving).integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding φ

/-- `|log| · φ` is integrable, with a bound of linear growth. -/
theorem Dns.log_aux (h : Dns φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℂ, Integrable (fun w => |Real.log ‖x - w‖| * φ w) ∧
    ∫ w, |Real.log ‖x - w‖| * φ w ≤ ‖x‖ + M := by
  obtain ⟨M, hM⟩ := h.cont.bounded_above_of_compact_support h.comp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hI0 : 0 ≤ ∫ w, logBallFun w := integral_nonneg fun w => logBallFun_nonneg w
  refine ⟨10 + M * ∫ w, logBallFun w, by positivity, fun x => ?_⟩
  have h1 : Integrable fun w => (‖x‖ + 10) * φ w := h.int.const_mul _
  have h2 : Integrable fun w => M * logBallFun (x - w) := (integrable_logBallFun.comp_sub_left x).const_mul M
  have hle : ∀ w, |Real.log ‖x - w‖| * φ w ≤ (‖x‖ + 10) * φ w + M * logBallFun (x - w) := fun w => by
    have h3 := abs_log_norm_le (x - w)
    have h4 := h.nonneg w
    have h5 : φ w ≤ M := (le_abs_self _).trans (hM w)
    have h6 := logBallFun_nonneg (x - w)
    have h7 : ‖x - w‖ * φ w ≤ (‖x‖ + 10) * φ w := by
      by_cases hw : φ w = 0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [h.supp w hw])) h4
    have h8 := mul_le_mul_of_nonneg_right h3 h4
    have h9 := mul_le_mul_of_nonneg_right h5 h6
    nlinarith
  have hm : Measurable fun w : ℂ => |Real.log ‖x - w‖| * φ w :=
    ((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).abs).mul h.cont.measurable
  have hi : Integrable (fun w => |Real.log ‖x - w‖| * φ w) := (h1.add h2).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (h.nonneg w))]; exact hle w)
  refine ⟨hi, (integral_mono hi (h1.add h2) hle).trans (le_of_eq ?_)⟩
  have e := integral_add h1 h2
  simp only [Pi.add_apply] at e ⊢
  rw [e, integral_const_mul, integral_const_mul, h.mass, integral_sub_left_eq_self]; ring

theorem Dns.prof (h : Dns φ) : ∃ B, 0 ≤ B ∧ Prof B φ := by
  obtain ⟨M, hM, hb⟩ := h.log_aux
  exact ⟨100 + M, by positivity, h, fun x hx => (hb x).2.trans (by linarith)⟩

theorem Dns.int_log (h : Dns φ) (x : ℂ) : Integrable fun w => Real.log ‖x - w‖ * φ w := by
  obtain ⟨M, -, hb⟩ := h.log_aux
  refine (hb x).1.mono' ((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).mul
    h.cont.measurable).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (h.nonneg w)]

theorem Dns.lp_le (h : Dns φ) (x : ℂ) : |lp φ x| ≤ ∫ w, |Real.log ‖x - w‖| * φ w := by
  unfold lp
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun w => ?_)))
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h.nonneg w)]

theorem measurable_lp (hψ : Continuous ψ) : Measurable (lp ψ) := by
  have h : Measurable fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖ * ψ p.2 :=
    (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).mul (hψ.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem Dns.int_lam (hφ : Dns φ) (hψ : Dns ψ) (v : ℂ) : Integrable fun z => φ z * lp ψ (v + z) := by
  obtain ⟨M, hM, hb⟩ := hψ.log_aux
  have hc : Integrable fun z => φ z * (‖v + z‖ + M) :=
    (hφ.cont.mul (by fun_prop)).integrable_of_hasCompactSupport hφ.comp.mul_right
  refine hc.mono' (hφ.cont.measurable.mul ((measurable_lp hψ.cont).comp (measurable_const.add measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hφ.nonneg z), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hψ.lp_le _).trans (hb _).2) (hφ.nonneg z)

/-- An average against a density differs from `c` by at most the bound on the support. -/
theorem Dns.avg (hφ : Dns φ) {F : ℂ → ℝ} (hF : Integrable fun z => φ z * F z) {c e : ℝ}
    (h : ∀ z, ‖z‖ ≤ 10 → |F z - c| ≤ e) : |(∫ z, φ z * F z) - c| ≤ e := by
  have e1 : (∫ z, φ z * F z) - c = ∫ z, φ z * (F z - c) := by
    simp only [mul_sub]
    rw [integral_sub hF (hφ.int.mul_const c), integral_mul_const, hφ.mass, one_mul]
  rw [e1, ← Real.norm_eq_abs]
  have h2 : ∫ z, φ z * e = e := by rw [integral_mul_const, hφ.mass, one_mul]
  refine (norm_integral_le_of_norm_le (hφ.int.mul_const e) (ae_of_all _ fun z => ?_)).trans_eq h2
  rw [norm_mul, Real.norm_of_nonneg (hφ.nonneg z), Real.norm_eq_abs]
  by_cases hz : φ z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h z (hφ.supp z hz)) (hφ.nonneg z)

theorem lam_near (hφ : Dns φ) (hψ : Prof B ψ) {v : ℂ} (hv : ‖v‖ ≤ 90) : |Lam φ ψ v| ≤ B := by
  have := hφ.avg (hφ.int_lam hψ.toDns v) (c := 0) (e := B) fun z hz => by
    rw [sub_zero]
    exact (hψ.lp_le _).trans (hψ.pot _ ((norm_add_le _ _).trans (by linarith)))
  rwa [sub_zero] at this

theorem log_far {v y : ℂ} (hv : 40 ≤ ‖v‖) (hy : ‖y‖ ≤ 20) : |Real.log ‖v + y‖ - Real.log ‖v‖| ≤ 40 / ‖v‖ := by
  have hv0 : 0 < ‖v‖ := by linarith
  have h1 : ‖v‖ - 20 ≤ ‖v + y‖ := by
    have := norm_sub_le (v + y) y
    rw [add_sub_cancel_right] at this; linarith
  have h2 : ‖v + y‖ ≤ ‖v‖ + 20 := (norm_add_le _ _).trans (by linarith)
  have h0 : 0 < ‖v + y‖ := by linarith
  have k1 := Real.log_le_sub_one_of_pos (div_pos h0 hv0)
  have k2 := Real.log_le_sub_one_of_pos (div_pos hv0 h0)
  rw [Real.log_div h0.ne' hv0.ne'] at k1
  rw [Real.log_div hv0.ne' h0.ne'] at k2
  have k3 : ‖v + y‖ / ‖v‖ - 1 ≤ 40 / ‖v‖ := by
    rw [div_sub_one hv0.ne']; exact div_le_div_of_nonneg_right (by linarith) hv0.le
  have k4 : ‖v‖ / ‖v + y‖ - 1 ≤ 40 / ‖v‖ := by
    rw [div_sub_one h0.ne', div_le_div_iff₀ h0 hv0]
    nlinarith
  rw [abs_le]; constructor <;> linarith

theorem lam_far (hφ : Dns φ) (hψ : Dns ψ) {v : ℂ} (hv : 40 ≤ ‖v‖) : |Lam φ ψ v - Real.log ‖v‖| ≤ 40 / ‖v‖ := by
  refine hφ.avg (hφ.int_lam hψ v) fun z hz => ?_
  have h := hψ.avg (F := fun w => Real.log ‖v + z - w‖) ((hψ.int_log (v + z)).congr (ae_of_all _ fun w => mul_comm _ _))
    (c := Real.log ‖v‖) (e := 40 / ‖v‖) fun w hw => by
      have := log_far hv (y := z - w) ((norm_sub_le _ _).trans (by linarith))
      rwa [← add_sub_assoc] at this
  have e : lp ψ (v + z) = ∫ w, ψ w * Real.log ‖v + z - w‖ := integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
  rwa [e]

/-! ## Change of variable -/

theorem integral_atScale (φ : ℂ → ℝ) (x : ℂ) (s : ℝ) (F : ℂ → ℝ) :
    ∫ w, F w * atScale φ x s w = ∫ z, φ z * F (x + Real.exp (-s) • z) := by
  have he := Real.exp_pos s
  have h1 := Measure.integral_comp_smul (volume : Measure ℂ) (fun z => φ z * F (x + Real.exp (-s) • z)) (Real.exp s)
  have h2 := integral_sub_right_eq_self (μ := (volume : Measure ℂ))
    (fun w => φ (Real.exp s • w) * F (x + Real.exp (-s) • Real.exp s • w)) x
  rw [h1, Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul] at h2
  have h3 : ∀ w, F w * atScale φ x s w = Real.exp s ^ 2 * (φ (Real.exp s • (w - x)) * F (x + Real.exp (-s) • Real.exp s • (w - x))) :=
    fun w => by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, add_sub_cancel]
      unfold atScale
      rw [Complex.real_smul]; ring
  simp only [h3]
  rw [integral_const_mul, h2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The potential at scale `ε`: `∫ log |x + ε z' - (u + ε w)| ψ(w) dw`. -/
theorem lp_scale (hψ : Dns ψ) (t u : ℂ) (z : ℂ) (s : ℝ) :
    ∫ w, ψ w * Real.log ‖t + Real.exp (-s) • z - (u + Real.exp (-s) • w)‖ = -s + lp ψ (Real.exp s • (t - u) + z) := by
  have he := Real.exp_pos (-s)
  set v := Real.exp s • (t - u) + z with hv
  have h1 : ∀ᵐ w : ℂ, ψ w * Real.log ‖t + Real.exp (-s) • z - (u + Real.exp (-s) • w)‖ = -s * ψ w + Real.log ‖v - w‖ * ψ w := by
    have h0 : ∀ᵐ w : ℂ, w ≠ v := measure_eq_zero_iff_ae_notMem.1 (measure_singleton v)
    filter_upwards [h0] with w hw
    have e1 : t + Real.exp (-s) • z - (u + Real.exp (-s) • w) = Real.exp (-s) • (v - w) := by
      rw [hv, smul_sub, smul_add, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]; ring
    rw [e1, norm_smul, Real.norm_of_nonneg he.le, Real.log_mul he.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hw.symm)), Real.log_exp]
    ring
  rw [integral_congr_ae h1]
  have := integral_add (hψ.int.const_mul (-s)) (hψ.int_log v)
  rw [this, integral_const_mul, hψ.mass, mul_one]; rfl

end MoT.S03A1B
