import IGBlueprint.Lib.N76_1FinRefl
import MoT.S03F1A

/-!
# F1, part C: the kernels are integrable against tests

`Ker V kerC`, `Ker V kerH` for every window `V`, `Ker dWin kerD`; reflection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open LQGMetric (logBallFun logBallFun_nonneg integrable_logBallFun abs_log_norm_le)
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

theorem measurable_kerC : Measurable fun p : ℂ × ℂ => kerC p.1 p.2 := by
  unfold kerC
  exact (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg

theorem kerC_symm (z w : ℂ) : kerC z w = kerC w z := by unfold kerC; rw [norm_sub_rev]

theorem abs_kerC_le (z w : ℂ) : |kerC z w| ≤ ‖z - w‖ + logBallFun (z - w) := by
  unfold kerC; rw [abs_neg]; exact abs_log_norm_le _

theorem logBallFun_neg (u : ℂ) : logBallFun (-u) = logBallFun u := by
  unfold LQGMetric.logBallFun
  by_cases h : u ∈ closedBall (0 : ℂ) 1
  · rw [indicator_of_mem h, indicator_of_mem (by simpa using h), norm_neg]
  · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]

/-- `log|z-w|` is integrable against bounded functions of bounded support, with respect to Lebesgue
measure in the first and any finite measure in the second variable. -/
theorem integrable_kerC_mix {σ : Measure ℂ} [IsFiniteMeasure σ] {φ ψ : ℂ → ℝ} {M N R : ℝ}
    (hφm : Measurable φ) (hψm : Measurable ψ) (hM : ∀ z, |φ z| ≤ M) (hN : ∀ z, |ψ z| ≤ N)
    (hφ : ∀ z, R < ‖z‖ → φ z = 0) (hψ : ∀ᵐ w ∂σ, R < ‖w‖ → ψ w = 0) :
    Integrable (fun p : ℂ × ℂ => kerC p.1 p.2 * φ p.1 * ψ p.2) (volume.prod σ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  have hmeas : Measurable fun p : ℂ × ℂ => kerC p.1 p.2 * φ p.1 * ψ p.2 :=
    (measurable_kerC.mul (hφm.comp measurable_fst)).mul (hψm.comp measurable_snd)
  set B : Set ℂ := closedBall 0 R
  have hBi : Integrable (B.indicator fun _ : ℂ => 2 * |R|) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hdom (w : ℂ) : Integrable fun z => M * N * (B.indicator (fun _ => 2 * |R|) z +
      logBallFun (z - w)) :=
    (hBi.add (integrable_logBallFun.comp_sub_right w)).const_mul _
  have hbd : ∀ w, (R < ‖w‖ → ψ w = 0) → ∀ z, ‖kerC z w * φ z * ψ w‖ ≤
      M * N * (B.indicator (fun _ => 2 * |R|) z + logBallFun (z - w)) := by
    intro w hw z
    have hnn : 0 ≤ B.indicator (fun _ : ℂ => 2 * |R|) z + logBallFun (z - w) :=
      add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (logBallFun_nonneg _)
    by_cases hz : ‖z‖ ≤ R
    · by_cases hw' : ‖w‖ ≤ R
      · rw [indicator_of_mem (by simpa [B] using hz)] at hnn ⊢
        have h1 : |kerC z w| ≤ 2 * |R| + logBallFun (z - w) :=
          (abs_kerC_le z w).trans (by
            have := norm_sub_le z w
            have := le_abs_self R
            linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |kerC z w| * |φ z| * |ψ w| = (|φ z| * |ψ w|) * |kerC z w| := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul (hM z) (hN w) (abs_nonneg _) hM0) h1 (abs_nonneg _)
            (mul_nonneg hM0 hN0)
      · rw [hw (not_le.1 hw'), mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 hN0) hnn
    · rw [hφ z (not_le.1 hz), mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 hN0) hnn
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [hψ] with w hw
    exact (hdom w).mono' (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (hbd w hw))
  · refine Integrable.of_bound (C := M * N * ((∫ z, B.indicator (fun _ => 2 * |R|) z) +
      ∫ z, logBallFun z)) ?_ ?_
    · exact (hmeas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    · filter_upwards [hψ] with w hw
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hdom w)
        (Eventually.of_forall (hbd w hw))).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_add hBi (integrable_logBallFun.comp_sub_right w),
        integral_sub_right_eq_self (fun z => logBallFun z) w]

theorem integrable_kerC {φ ψ : ℂ → ℝ} {M N R : ℝ}
    (hφm : Measurable φ) (hψm : Measurable ψ) (hM : ∀ z, |φ z| ≤ M) (hN : ∀ z, |ψ z| ≤ N)
    (hφ : ∀ z, R < ‖z‖ → φ z = 0) (hψ : ∀ z, R < ‖z‖ → ψ z = 0) :
    Integrable (fun p : ℂ × ℂ => kerC p.1 p.2 * φ p.1 * ψ p.2) (volume.prod volume) := by
  have hr : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have h1 := integrable_kerC_mix (σ := volume.restrict (closedBall (0 : ℂ) R)) hφm hψm hM hN hφ
    (Eventually.of_forall hψ)
  have e : (volume : Measure ℂ).prod (volume.restrict (closedBall (0 : ℂ) R)) =
      (volume.prod volume).restrict (univ ×ˢ closedBall (0 : ℂ) R) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e] at h1
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero h1 fun p hp => ?_
  have : R < ‖p.2‖ := by simpa using hp
  rw [hψ _ this, mul_zero]

theorem ker_kerC (V : Window) : Ker V kerC := by
  refine ⟨kerC_symm, fun φ ψ => ?_⟩
  obtain ⟨M, -, hM⟩ := exists_bdd φ
  obtain ⟨N, -, hN⟩ := exists_bdd ψ
  obtain ⟨R, -, hR⟩ := exists_ball φ
  obtain ⟨R', -, hR'⟩ := exists_ball ψ
  exact integrable_kerC (R := max R R') φ.continuous.measurable ψ.continuous.measurable hM hN
    (fun z hz => hR z ((le_max_left _ _).trans_lt hz))
    fun z hz => hR' z ((le_max_right _ _).trans_lt hz)

/-! ## Reflection -/

theorem norm_star_sub (z w : ℂ) : ‖star z - star w‖ = ‖z - w‖ := by
  rw [← star_sub, norm_star]

theorem kerH_eq (z w : ℂ) : kerH z w = kerC z w + kerC z (star w) := by
  unfold kerH kerC; ring

theorem kerC_star (z w : ℂ) : kerC (star z) w = kerC z (star w) := by
  unfold kerC; rw [← norm_star_sub (star z) w, star_star]

theorem kerH_symm (z w : ℂ) : kerH z w = kerH w z := by
  rw [kerH_eq, kerH_eq, kerC_symm z w, ← kerC_star, kerC_symm (star z) w]

theorem integral_star (f : ℂ → ℝ) : ∫ z, f (star z) = ∫ z, f z :=
  Lib.N76_1Fin.integral_star f

theorem measurePreserving_star : MeasurePreserving (star : ℂ → ℂ) volume volume :=
  Complex.conjLIE.measurePreserving

theorem integrable_refl {V : Window} (φ ψ : Test V) :
    Integrable (fun p : ℂ × ℂ => kerC p.1 (star p.2) * φ p.1 * ψ p.2) (volume.prod volume) := by
  obtain ⟨M, -, hM⟩ := exists_bdd φ
  obtain ⟨N, -, hN⟩ := exists_bdd ψ
  obtain ⟨R, -, hR⟩ := exists_ball φ
  obtain ⟨R', -, hR'⟩ := exists_ball ψ
  have h1 := integrable_kerC (φ := φ) (ψ := fun w => ψ (star w)) (R := max R R')
    φ.continuous.measurable (ψ.continuous.comp continuous_star).measurable hM (fun z => hN _)
    (fun z hz => hR z ((le_max_left _ _).trans_lt hz))
    fun z hz => hR' _ (by rw [norm_star]; exact (le_max_right _ _).trans_lt hz)
  have h2 := ((MeasurePreserving.id (volume : Measure ℂ)).prod
    measurePreserving_star).integrable_comp_of_integrable h1
  refine h2.congr (Eventually.of_forall fun p => ?_)
  simp [Function.comp_apply]

theorem ker_kerH (V : Window) : Ker V kerH := by
  refine ⟨kerH_symm, fun φ ψ => ?_⟩
  refine (((ker_kerC V).int φ ψ).add (integrable_refl φ ψ)).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, kerH_eq]; ring

theorem ker_kerD : Ker dWin kerD := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · unfold kerD
    rw [norm_sub_rev z w, ← norm_star (1 - z * star w)]
    congr 3
    simp [mul_comm]
  · have hD (φ : Test dWin) {z : ℂ} (hz : z ∈ tsupport φ) : ‖z‖ < 1 := by
      have h1 : z ∈ points dWin := φ.tsupport_subset hz
      have h2 : z ∈ interior IGBlueprint.D := h1
      rw [show IGBlueprint.D = ball (0 : ℂ) 1 from rfl, isOpen_ball.interior_eq] at h2
      simpa using h2
    have hK : IsCompact (tsupport φ ×ˢ tsupport ψ) :=
      φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact
    have hc : ContinuousOn (fun p : ℂ × ℂ => -Real.log ‖1 - p.1 * star p.2‖ * φ p.1 * ψ p.2)
        (tsupport φ ×ˢ tsupport ψ) := by
      refine ((ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun p hp => ?_)).mul
        (φ.continuous.comp continuous_fst).continuousOn).mul
        (ψ.continuous.comp continuous_snd).continuousOn
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro h
      have h1 : ‖p.1 * star p.2‖ < 1 := by
        rw [norm_mul, norm_star]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hD φ hp.1) (hD ψ hp.2).le
      rw [← h, norm_one] at h1
      exact lt_irrefl _ h1
    have h1 : Integrable (fun p : ℂ × ℂ => -Real.log ‖1 - p.1 * star p.2‖ * φ p.1 * ψ p.2)
        (volume.prod volume) := by
      refine (hc.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero fun p hp => ?_
      rcases not_and_or.1 hp with h | h
      · rw [image_eq_zero_of_notMem_tsupport h]; ring
      · rw [image_eq_zero_of_notMem_tsupport h]; ring
    refine (((ker_kerC dWin).int φ ψ).add h1).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, kerD, kerC]; ring

theorem Model.ker {U : Window} {K : ℂ → ℂ → ℝ} (h : Model U K) : Ker U K := by
  cases h
  · exact ker_kerC _
  · exact ker_kerH _
  · exact ker_kerD

end MoT.S03F1
