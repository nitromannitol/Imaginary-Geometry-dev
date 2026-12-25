import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# S10, bridge, part B: the energies of the smooth averages converge

`tendsto_cov`: `∬ K d(mol μ ε) d(mol ν ε') → ∬ K dμ dν` for `(ε,ε') → 0` in `[0,∞)²`, `K = neumannH`, for
all admissible `μ`, `ν`. No rate is claimed. The bound for dominated convergence is
`neumannH`-bound `≤ C + 2 log⁻|t-s|`, after the mean over the two bumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov)
open QuantumZipper.TReg (psi1 cpl measurable_cpl)
open scoped NNReal ENNReal Real ComplexConjugate

namespace MoT.S10

local notation "β" => QuantumZipper.TReg.beta

/-- `log⁻|z|` with values in `[0,∞]`. -/
def lm (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (-Real.log ‖z‖)

theorem measurable_lm : Measurable lm :=
  ENNReal.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm).neg

theorem lm_mono {a b : ℂ} {c : ℝ} (hc : 0 < c) (ha : 0 < ‖a‖) (h : c * ‖a‖ ≤ ‖b‖) :
    lm b ≤ lm a + ENNReal.ofReal (-Real.log c) := by
  unfold lm
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul hc.ne' ha.ne'] at this
  linarith

/-- The potential of the bump law is bounded. -/
theorem exists_beta_pot : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ c : ℂ, ∫⁻ u, lm (c + u) ∂β ≤ C := by
  obtain ⟨M, hM⟩ := QuantumZipper.TReg.psi1_continuous.bounded_above_of_compact_support
    QuantumZipper.TReg.psi1_hasCompactSupport
  refine ⟨ENNReal.ofReal M * ∫⁻ x : ℂ, ENNReal.ofReal (-Real.log ‖x‖),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top QuantumZipper.admissible_lintegral_logNeg_lt_top, fun c => ?_⟩
  have hm : Measurable fun u => lm (c + u) := measurable_lm.comp (measurable_const_add c)
  rw [QuantumZipper.TReg.beta, lintegral_withDensity_eq_lintegral_mul _
    QuantumZipper.TReg.measurable_ofReal_psi1 hm]
  calc _ ≤ ∫⁻ u, ENNReal.ofReal M * lm (c + u) := lintegral_mono fun u => by
        simp only [Pi.mul_apply]
        gcongr
        exact (le_abs_self _).trans (hM u)
    _ = ENNReal.ofReal M * ∫⁻ u, lm (c + u) := lintegral_const_mul _ hm
    _ = _ := by
      congr 1
      exact lintegral_add_left_eq_self (fun x : ℂ => lm x) c

theorem beta_ae : ∀ᵐ u ∂β, ‖u‖ ≤ 1 / 2 := QuantumZipper.TReg.beta_ae_norm_le

theorem norm_off_le {ε : ℝ} (hε : 0 ≤ ε) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(ε : ℂ) * (Complex.I + u)‖ ≤ 3 / 2 * ε := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
  have := norm_add_le Complex.I u
  rw [Complex.norm_I] at this
  nlinarith

theorem beta_ne (a : ℂ) : ∀ᵐ u ∂β, u ≠ a := by
  have h : β ≪ volume := withDensity_absolutelyContinuous _ _
  exact h.ae_le (compl_mem_ae_iff.2 (measure_singleton a))

/-- One bump: `∫ log⁻|c + εu| ≤ log⁻ ε + C`. -/
theorem pot_scale {C : ℝ≥0∞} (hC : ∀ c : ℂ, ∫⁻ u, lm (c + u) ∂β ≤ C) {ε : ℝ} (hε : 0 < ε) (c : ℂ) :
    ∫⁻ u, lm (c + (ε : ℂ) * u) ∂β ≤ ENNReal.ofReal (-Real.log ε) + C := by
  have h0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h1 : ∀ᵐ u ∂β, lm (c + (ε : ℂ) * u) ≤ ENNReal.ofReal (-Real.log ε) + lm (c / ε + u) := by
    filter_upwards [beta_ne (-(c / ε))] with u hu
    have he : c + (ε : ℂ) * u = (ε : ℂ) * (c / ε + u) := by field_simp
    have hn : ‖c / ε + u‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hu (eq_neg_of_add_eq_zero_right h)
    unfold lm
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, Real.log_mul hε.ne' hn]
    linarith
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  gcongr
  exact hC _

/-- `log⁻` of the distance of the two shifted points, in the mean over the bumps. -/
theorem pot_two {C : ℝ≥0∞} (hC : ∀ c : ℂ, ∫⁻ u, lm (c + u) ∂β ≤ C) {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') {t s : ℂ} (hts : t ≠ s) :
    ∫⁻ q, lm (cpl ε (t, q.1) - cpl ε' (s, q.2)) ∂(Measure.prod β β) ≤
      lm (t - s) + ENNReal.ofReal (Real.log 6) + C := by
  have hd : 0 < ‖t - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hts)
  have hm : Measurable fun q : ℂ × ℂ => lm (cpl ε (t, q.1) - cpl ε' (s, q.2)) :=
    measurable_lm.comp (((measurable_cpl ε).comp (measurable_const.prodMk measurable_fst)).sub
      ((measurable_cpl ε').comp (measurable_const.prodMk measurable_snd)))
  have hae : ∀ᵐ q ∂(Measure.prod β β), ‖q.1‖ ≤ 1 / 2 ∧ ‖q.2‖ ≤ 1 / 2 :=
    (Measure.quasiMeasurePreserving_fst.ae beta_ae).and (Measure.quasiMeasurePreserving_snd.ae beta_ae)
  set m := max ε ε' with hmdef
  have hm0 : 0 ≤ m := hε.trans (le_max_left _ _)
  by_cases hcase : 6 * m ≤ ‖t - s‖
  · have h1 : ∀ᵐ q ∂(Measure.prod β β), lm (cpl ε (t, q.1) - cpl ε' (s, q.2)) ≤
        lm (t - s) + ENNReal.ofReal (Real.log 6) := by
      filter_upwards [hae] with q hq
      have e1 := norm_off_le hε hq.1
      have e2 := norm_off_le hε' hq.2
      have m1 : ε ≤ m := le_max_left _ _
      have m2 : ε' ≤ m := le_max_right _ _
      have h2 : 1 / 2 * ‖t - s‖ ≤ ‖cpl ε (t, q.1) - cpl ε' (s, q.2)‖ := by
        have h3 : t - s = (cpl ε (t, q.1) - cpl ε' (s, q.2)) - (ε : ℂ) * (Complex.I + q.1)
            + (ε' : ℂ) * (Complex.I + q.2) := by simp only [cpl]; ring
        have h4 : ‖t - s‖ ≤ ‖cpl ε (t, q.1) - cpl ε' (s, q.2)‖ + ‖(ε : ℂ) * (Complex.I + q.1)‖
            + ‖(ε' : ℂ) * (Complex.I + q.2)‖ := by
          conv_lhs => rw [h3]
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        linarith
      refine (lm_mono (by norm_num) hd h2).trans ?_
      gcongr
      rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by norm_num)
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact le_self_add
  · push Not at hcase
    have hmp : 0 < m := by linarith
    have hlog : ENNReal.ofReal (-Real.log m) ≤ lm (t - s) + ENNReal.ofReal (Real.log 6) := by
      unfold lm
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have := Real.log_le_log hd hcase.le
      rw [Real.log_mul (by norm_num) hmp.ne'] at this
      linarith
    refine le_trans ?_ (add_le_add hlog le_rfl)
    rcases max_choice ε ε' with h | h
    · rw [← hmdef] at h
      rw [lintegral_prod_symm _ hm.aemeasurable]
      calc _ ≤ ∫⁻ _, (ENNReal.ofReal (-Real.log m) + C) ∂β := lintegral_mono fun u' => ?_
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      refine le_trans (le_of_eq (lintegral_congr fun u => ?_))
        (pot_scale hC hmp (t + (ε : ℂ) * Complex.I - cpl ε' (s, u')))
      simp only [cpl, h]; congr 1; ring
    · rw [← hmdef] at h
      rw [lintegral_prod _ hm.aemeasurable]
      calc _ ≤ ∫⁻ _, (ENNReal.ofReal (-Real.log m) + C) ∂β := lintegral_mono fun u => ?_
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      refine le_trans (le_of_eq (lintegral_congr fun u' => ?_))
        (pot_scale hC hmp (s + (ε' : ℂ) * Complex.I - cpl ε (t, u)))
      simp only [cpl, h, lm]
      rw [← norm_neg]; congr 4; ring

/-! ## The kernel -/

/-- The bound of the Neumann kernel on a half-disk. -/
theorem abs_neu_le {R : ℝ} {x y : ℂ} (hx : 0 ≤ x.im ∧ ‖x‖ ≤ R) (hy : 0 ≤ y.im ∧ ‖y‖ ≤ R) (hxy : x ≠ y) :
    |neumannH x y| ≤ 2 * Real.log (max (2 * R) 1) + 2 * max 0 (-Real.log ‖x - y‖) := by
  have h1 := QuantumZipper.le_log_norm_sub_conj_of_ne (x := x) (y := y) hx.1 hy.1 hxy
  have h2 := QuantumZipper.log_norm_sub_conj_le_of_compact (K := Metric.closedBall 0 R) subset_rfl
      (mem_closedBall_zero_iff.2 hx.2) (mem_closedBall_zero_iff.2 hy.2)
  have h3 : 0 ≤ Real.log (max (2 * R) 1) := Real.log_nonneg (le_max_right _ _)
  have m1 := le_max_left 0 (-Real.log ‖x - y‖)
  have m2 := le_max_right 0 (-Real.log ‖x - y‖)
  unfold neumannH
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Both bumps out: the mean of the kernel over the two bumps. -/
def avK (p : ℝ × ℝ) (x : ℂ × ℂ) : ℝ :=
  ∫ q, neumannH (cpl p.1 (x.1, q.1)) (cpl p.2 (x.2, q.2)) ∂(Measure.prod β β)

theorem lm_ae_ne {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) :
    ∀ᵐ x ∂μ.prod ν, x.1 ≠ x.2 := by
  have := hμ.1; have := hν.1
  have hd : MeasurableSet {x : ℂ × ℂ | x.1 ≠ x.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine (Measure.ae_prod_iff_ae_ae hd).2 (Eventually.of_forall fun a => ?_)
  have := QuantumZipper.noAtoms_of_isAdmissibleH hν a
  refine mem_ae_iff.2 (measure_mono_null (fun y hy => ?_) this)
  have h : ¬ a ≠ y := hy
  exact (not_not.1 h).symm

end MoT.S10
