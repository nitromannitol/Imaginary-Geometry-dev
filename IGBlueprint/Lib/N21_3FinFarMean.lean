import IGBlueprint.Lib.N21_3FinFar
import IGBlueprint.Lib.N21_3Coef
import SupercriticalConformalCovariance.TV.DiskCovariance

/-! # Node 21.3: the exterior mean and variance far from the hull

`far_mean`: on `|z| ≥ ρ` the exterior mean differs from a constant by `O(e^s)`.
`far_green`: for a test `φ` supported in `|z| ≥ ρ`, the Green covariance of the complement of the
hull at time `s` is `planeCov φ φ + 2 m ∫ log|z| φ - s m² + O(e^s)`, with `m = mass φ`.

This is a copy of `N21_2FinFarMean` with lower imports: that file imports the statement file of node 21.3
(through `CompactExits`), which a provider of node 21.3 must not do. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_3Fin

open N21_3 N21_2Fin SupercriticalConformalCovariance QuantumZipper.K3

variable {e : PlaneRay}

theorem denQ_near (he : e.generated) (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    ‖denQ e s w - 1‖ ≤ 10 * ‖w‖ := by
  by_cases hw0 : w = 0
  · rw [hw0, (denQ_props (rd he s)).2.2, sub_self, norm_zero, mul_zero]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : denQ e s w - 1 = (normG e s w - w) / w := by
    rw [denQ, dslope_of_ne _ hw0, slope_def_field, recipChart_zero (rd he s), sub_zero, sub_zero,
      normG, sub_div, div_self hw0, mul_div_assoc]
  rw [h1, norm_div, div_le_iff₀ hwn]
  exact (normG_near he s hw).trans (le_of_eq (by ring))

theorem denL_near (he : e.generated) (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 20) :
    ‖denL e s w - 1‖ ≤ 40 * ‖w‖ := by
  have h1 : denL e s w = deriv (normG e s) w := (deriv_const_mul_field _).symm
  rw [h1]; exact normG_deriv he s hw

theorem extQ_near (he : e.generated) (s : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 80) :
    ‖extQ e s w‖ ≤ 60 * ‖w‖ := by
  have hf := rd he s
  have hsub : ball (0 : ℂ) (1 / 80) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  refine (log_small (F := extQ e s) (D := denQ e s) (δ := 1 / 80) (c := 40) (by norm_num)
    (by norm_num) (by norm_num)
    ((differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1).continuousOn.mono hsub)
    ((denQ_props hf).1.continuousOn.mono hsub) (extDisc_zero _) (fun v hv => ?_) (fun v hv => ?_)
    (mem_ball_zero_iff.2 hw)).trans (le_of_eq (by ring))
  · by_cases hv0 : v = 0
    · rw [hv0, (denQ_props hf).2.2, show extQ e s 0 = 0 from extDisc_zero _, Complex.exp_zero, mul_one]
    · exact exp_extQ_mul_denQ hf (mem_puncDisc (hsub hv) hv0)
  · have hv1 := mem_ball_zero_iff.1 hv
    refine (denQ_near he s (by linarith)).trans ?_
    linarith [norm_nonneg v]

theorem extL_near (he : e.generated) (s : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 80) :
    ‖extL e s w‖ ≤ 60 * ‖w‖ := by
  have hf := rd he s
  have hsub : ball (0 : ℂ) (1 / 80) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  refine (log_small (F := extL e s) (D := denL e s) (δ := 1 / 80) (c := 40) (by norm_num)
    (by norm_num) (by norm_num)
    ((differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1).continuousOn.mono hsub)
    ((denL_props hf).1.continuousOn.mono hsub) (extDisc_zero _) (fun v hv => ?_) (fun v hv => ?_)
    (mem_ball_zero_iff.2 hw)).trans (le_of_eq (by ring))
  · by_cases hv0 : v = 0
    · rw [hv0, (denL_props hf).2.2, show extL e s 0 = 0 from extDisc_zero _, Complex.exp_zero, mul_one]
    · exact exp_extL_mul_denL hf (mem_puncDisc (hsub hv) hv0)
  · have hv1 := mem_ball_zero_iff.1 hv
    exact denL_near he s (by linarith)

theorem arg_near {w c : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1 / 2) : |(1 - w * c).arg| ≤ 3 / 2 * ‖w‖ := by
  have h1 : ‖-(w * c)‖ = ‖w‖ := by rw [norm_neg, norm_mul, hc, mul_one]
  have h := Complex.norm_log_one_add_half_le_self (z := -(w * c)) (by rw [h1]; exact hw)
  rw [h1, ← sub_eq_add_neg] at h
  rw [← Complex.log_im]
  exact (Complex.abs_im_le_norm _).trans h

theorem harmonic_near (q C w₀ v₀ ρ : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    |(CircleWord.reciprocal w₀ v₀ ρ).harmonic q C w - (CircleWord.reciprocal w₀ v₀ ρ).harmonic q C 0| ≤
      (|2 / Real.sqrt q| + |ρ / Real.sqrt q|) * (3 / 2 * ‖w‖) := by
  have h1 : (CircleWord.reciprocal w₀ v₀ ρ).harmonic q C w -
      (CircleWord.reciprocal w₀ v₀ ρ).harmonic q C 0 =
      -(2 / Real.sqrt q * (1 - w * cis (-w₀)).arg) - ρ / Real.sqrt q * (1 - w * cis (-v₀)).arg := by
    unfold CircleWord.harmonic
    have e1 : ∀ z : ℂ, (∑ i, (CircleWord.reciprocal w₀ v₀ ρ).ρ i / Real.sqrt q *
        (1 - z * cis (-(CircleWord.reciprocal w₀ v₀ ρ).v i)).arg) =
        ρ / Real.sqrt q * (1 - z * cis (-v₀)).arg := fun z =>
      Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.reciprocal w₀ v₀ ρ).ρ i / Real.sqrt q *
        (1 - z * cis (-(CircleWord.reciprocal w₀ v₀ ρ).v i)).arg)
    rw [e1, e1]
    simp only [zero_mul, sub_zero, Complex.arg_one, mul_zero]
    show _ - 2 / Real.sqrt q * (1 - w * cis (-w₀)).arg - _ - _ = _
    ring
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (arg_near (Lib.norm_cis _) hw) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (arg_near (Lib.norm_cis _) hw) (abs_nonneg _))

/-- The constant in the estimate of the mean. -/
def farConst (p : Seed) : ℝ :=
  2 * ((|2 / Real.sqrt p.q| + |p.ρ / Real.sqrt p.q|) * (3 / 2) + 60 * (|p.a| + |p.σ| + |p.b|))

theorem farConst_nonneg (p : Seed) : 0 ≤ farConst p := by unfold farConst; positivity

/-- **The exterior mean is nearly constant far from the hull.** -/
theorem far_mean (he : e.generated) (p : Seed) {s ρ : ℝ} (hρ : 0 < ρ) (hs : 161 * Real.exp s ≤ ρ)
    {z : ℂ} (hz : ρ ≤ ‖z‖) :
    |e.extMean p s z - meanDisc e p s 0| ≤ farConst p * (Real.exp s / ρ) := by
  have hE : (0 : ℝ) < Real.exp s := Real.exp_pos s
  obtain ⟨hx, hw0, hw, -⟩ := far_coord he (show 10 * Real.exp s ≤ ‖z‖ by linarith)
  have hwp := jCoord_mem (rd he s) hx
  have h1 := meanDisc_eq (rd he s) p hwp
  rw [chart_jCoord (rd he s) hx] at h1
  rw [← h1]
  set w := e.jCoord s z
  have hwδ : ‖w‖ ≤ 2 * (Real.exp s / ρ) := by
    rw [← mul_div_assoc]
    exact hw.trans (div_le_div_of_nonneg_left (by positivity) hρ hz)
  have hδ : 2 * (Real.exp s / ρ) < 1 / 80 := by
    rw [← mul_div_assoc, div_lt_iff₀ hρ]; linarith
  have hQ := extQ_near he s (hwδ.trans_lt hδ)
  have hL := extL_near he s (hwδ.trans_lt hδ)
  have hH := harmonic_near p.q p.C (-e.U s) (-e.V s) p.ρ (w := w) (by linarith)
  have hQi := (Complex.abs_im_le_norm (extQ e s w)).trans hQ
  have hQr := (Complex.abs_re_le_norm (extQ e s w)).trans hQ
  have hLi := (Complex.abs_im_le_norm (extL e s w)).trans hL
  have h2 : meanDisc e p s w - meanDisc e p s 0 =
      ((e.lifted p.ρ s).harmonic p.q p.C w - (e.lifted p.ρ s).harmonic p.q p.C 0) +
        (p.a * (extQ e s w).im + -(p.σ * (extL e s w).im) + p.b * (extQ e s w).re) := by
    rw [meanDisc_zero]; unfold meanDisc; ring
  rw [h2]
  have h3 : |p.a * (extQ e s w).im + -(p.σ * (extL e s w).im) + p.b * (extQ e s w).re| ≤
      60 * (|p.a| + |p.σ| + |p.b|) * ‖w‖ := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_mul]
    have a1 := mul_le_mul_of_nonneg_left hQi (abs_nonneg p.a)
    have a2 := mul_le_mul_of_nonneg_left hLi (abs_nonneg p.σ)
    have a3 := mul_le_mul_of_nonneg_left hQr (abs_nonneg p.b)
    linarith
  refine (abs_add_le _ _).trans ((add_le_add hH h3).trans ?_)
  have hc : 0 ≤ (|2 / Real.sqrt p.q| + |p.ρ / Real.sqrt p.q|) * (3 / 2) +
      60 * (|p.a| + |p.σ| + |p.b|) := by positivity
  have := mul_le_mul_of_nonneg_left hwδ hc
  unfold farConst; linarith

/-! ## The variance -/

/-- The kernel of the variance far from the hull. -/
def farKer (s : ℝ) (z z' : ℂ) : ℝ := -Real.log ‖z - z'‖ + Real.log ‖z‖ + Real.log ‖z'‖ - s

theorem discG_eq (w w' : ℂ) : discG 0 1 w w' = -Real.log ‖w - w'‖ - TV.diskHarmonicKernel 1 w w' := by
  simp only [discG, TV.diskHarmonicKernel, Complex.ofReal_zero, sub_zero]
  ring

/-- The Green function of the disc in the chart far from the hull. -/
theorem far_kernel (he : e.generated) {s ρ : ℝ} (hρ : 0 < ρ) (hs : 160 * Real.exp s ≤ ρ) {z z' : ℂ}
    (hz : ρ ≤ ‖z‖) (hz' : ρ ≤ ‖z'‖) (hne : z ≠ z') :
    |discG 0 1 (e.jCoord s z) (e.jCoord s z') - farKer s z z'| ≤ 130 * Real.exp s / ρ := by
  have hE : (0 : ℝ) < Real.exp s := Real.exp_pos s
  obtain ⟨-, hw0, hw, -⟩ := far_coord he (show 10 * Real.exp s ≤ ‖z‖ by linarith)
  obtain ⟨-, hw0', hw', -⟩ := far_coord he (show 10 * Real.exp s ≤ ‖z'‖ by linarith)
  have h1 := far_diff he hρ hs hz hz' hne
  set w := e.jCoord s z
  set w' := e.jCoord s z'
  set δ := 2 * Real.exp s / ρ with hδdef
  have hδ : δ ≤ 1 / 80 := by rw [hδdef, div_le_iff₀ hρ]; linarith
  have hwδ : ‖w‖ ≤ δ := hw.trans (div_le_div_of_nonneg_left (by positivity) hρ hz)
  have hwδ' : ‖w'‖ ≤ δ := hw'.trans (div_le_div_of_nonneg_left (by positivity) hρ hz')
  have hδ0 : 0 < δ := by positivity
  have h2 : ‖-(w * (starRingEnd ℂ) w')‖ ≤ δ := by
    rw [norm_neg, norm_mul, RCLike.norm_conj]
    calc ‖w‖ * ‖w'‖ ≤ δ * δ := mul_le_mul hwδ hwδ' (norm_nonneg _) hδ0.le
      _ ≤ δ := by nlinarith
  have h3 := Complex.norm_log_one_add_half_le_self (h2.trans (by linarith))
  have h4 : |TV.diskHarmonicKernel 1 w w'| ≤ 3 / 2 * δ := by
    have e1 : TV.diskHarmonicKernel 1 w w' =
        -(Complex.log (1 + -(w * (starRingEnd ℂ) w'))).re := by
      rw [Complex.log_re, ← sub_eq_add_neg]
      simp [TV.diskHarmonicKernel]
    rw [e1, abs_neg]
    exact (Complex.abs_re_le_norm _).trans (h3.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  rw [discG_eq]
  have e2 : -Real.log ‖w - w'‖ - TV.diskHarmonicKernel 1 w w' - farKer s z z' =
      -(Real.log ‖w - w'‖ - (s + Real.log ‖z - z'‖ - Real.log ‖z‖ - Real.log ‖z'‖)) -
        TV.diskHarmonicKernel 1 w w' := by
    unfold farKer; ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add h1 h4).trans ?_
  rw [hδdef]
  have : 0 < Real.exp s / ρ := by positivity
  have e3 : 120 * Real.exp s / ρ + 3 / 2 * (2 * Real.exp s / ρ) = 123 * (Real.exp s / ρ) := by ring
  rw [e3, mul_div_assoc]; linarith

end IGBlueprint.Lib.N21_3Fin
