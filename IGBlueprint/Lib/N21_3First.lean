import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N21_3Mode

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

/-! # Node 21.3: the linear modes of the regular mean (IG.tex (first))

"Expand the regular conditional mean at zero as `N + Im(Jz) + O(|z|²)`." In the disc chart the
regular mean `meanDisc` is the real part of the holomorphic function

  `firstH = logPart(lifted) + (b − ia) extQ + iσ extL + (bs − πσ)`        (`re_firstH`),

where `logPart a q C` completes the harmonic mean of a word with `log(1 − z cis(−·))`
(`re_logPart`). Hence, against the cosine and sine modes `a(w) Re w`, `a(w) Im w` of a radial
bump (`integral_extMean_chart_re`, `_im`, and the pushed forms):

  `∫ mean · a Re w = Re firstH'(0)/2 ∫ a|w|²`,   `∫ mean · a Im w = −Im firstH'(0)/2 ∫ a|w|²`,

and `firstH'(0) = −(i/√q)(2 cis U + ρ cis V) + (b − ia) extQ'(0) + iσ extL'(0)`
(`deriv_firstH_zero`): the harmonic part of the linear modes is `−2i S` with
`S = c cis U + u cis V` (`c = 1/√q`, `u = ρ/(2√q)`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

section Log

theorem mem_slitPlane_one_sub {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ < 1) :
    1 - z * c ∈ slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have h1 : |(z * c).re| ≤ ‖z * c‖ := Complex.abs_re_le_norm _
  rw [norm_mul, hc, mul_one] at h1
  rw [Complex.sub_re, Complex.one_re]
  linarith [le_abs_self (z * c).re]

theorem hasDerivAt_log_one_sub {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => Complex.log (1 - w * c)) (-c / (1 - z * c)) z := by
  have h : HasDerivAt (fun w => 1 - w * c) (-c) z := by
    simpa using ((hasDerivAt_id z).mul_const c).const_sub 1
  exact h.clog (mem_slitPlane_one_sub hc hz)

/-- The holomorphic completion of the harmonic mean of a word. -/
def logPart (a : CircleWord) (q C : ℝ) (z : ℂ) : ℂ :=
  ((C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q : ℝ) : ℂ) +
    I * ((2 / Real.sqrt q : ℝ) : ℂ) * Complex.log (1 - z * cis (-a.w)) +
    ∑ i, I * ((a.ρ i / Real.sqrt q : ℝ) : ℂ) * Complex.log (1 - z * cis (-a.v i))

theorem re_logPart (a : CircleWord) (q C : ℝ) (z : ℂ) :
    (logPart a q C z).re = a.harmonic q C z := by
  unfold logPart CircleWord.harmonic
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.log_im, zero_mul, one_mul, mul_zero, sub_zero,
    zero_sub, Complex.mul_im, add_zero, Complex.log_re]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem differentiableOn_logPart (a : CircleWord) (q C : ℝ) :
    DifferentiableOn ℂ (logPart a q C) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hl : ∀ c : ℂ, ‖c‖ = 1 → DifferentiableAt ℂ (fun w => Complex.log (1 - w * c)) z :=
    fun c hc => (hasDerivAt_log_one_sub hc hz').differentiableAt
  exact (((differentiableAt_const _).add ((differentiableAt_const _).mul
    (hl _ (Lib.norm_cis _)))).add (DifferentiableAt.fun_sum fun i _ =>
      (differentiableAt_const _).mul (hl _ (Lib.norm_cis _)))).differentiableWithinAt

theorem hasDerivAt_logPart_zero (a : CircleWord) (q C : ℝ) :
    HasDerivAt (logPart a q C)
      (0 + I * ((2 / Real.sqrt q : ℝ) : ℂ) * (-cis (-a.w)) +
        ∑ i, I * ((a.ρ i / Real.sqrt q : ℝ) : ℂ) * (-cis (-a.v i))) 0 := by
  have hl : ∀ c : ℂ, ‖c‖ = 1 → HasDerivAt (fun w => Complex.log (1 - w * c)) (-c) 0 :=
    fun c hc => by simpa using hasDerivAt_log_one_sub hc (z := 0) (by simp)
  exact ((hasDerivAt_const (0 : ℂ) _).add ((hl _ (Lib.norm_cis (-a.w))).const_mul _)).add
    (HasDerivAt.fun_sum fun i _ => (hl _ (Lib.norm_cis (-a.v i))).const_mul _)

theorem hasDerivAt_logPart_reciprocal (q C w v ρ : ℝ) :
    HasDerivAt (logPart (CircleWord.reciprocal w v ρ) q C)
      (I * ((2 / Real.sqrt q : ℝ) : ℂ) * (-cis (-w)) +
        I * ((ρ / Real.sqrt q : ℝ) : ℂ) * (-cis (-v))) 0 := by
  have h := hasDerivAt_logPart_zero (CircleWord.reciprocal w v ρ) q C
  have hsum : (∑ i, I * (((CircleWord.reciprocal w v ρ).ρ i / Real.sqrt q : ℝ) : ℂ) *
      -cis (-(CircleWord.reciprocal w v ρ).v i)) =
      I * ((ρ / Real.sqrt q : ℝ) : ℂ) * (-cis (-v)) :=
    Fin.sum_univ_one (fun i : Fin 1 =>
      I * (((CircleWord.reciprocal w v ρ).ρ i / Real.sqrt q : ℝ) : ℂ) *
        -cis (-(CircleWord.reciprocal w v ρ).v i))
  rw [hsum, zero_add] at h
  exact h

end Log

section Chart

variable {e : PlaneRay} {s : ℝ}

/-- **The holomorphic function whose real part is the regular mean in the disc chart.** -/
def firstH (e : PlaneRay) (p : Seed) (s : ℝ) (w : ℂ) : ℂ :=
  logPart (e.lifted p.ρ s) p.q p.C w + ((p.b : ℂ) - I * p.a) * extQ e s w +
    (I * p.σ) * extL e s w + ((p.b * s - π * p.σ : ℝ) : ℂ)

theorem re_firstH (p : Seed) (w : ℂ) : (firstH e p s w).re = meanDisc e p s w := by
  simp only [firstH, meanDisc, Complex.add_re, re_logPart, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im,
    Complex.mul_im]
  ring

theorem differentiableOn_firstH (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    DifferentiableOn ℂ (firstH e p s) (ball 0 1) := by
  have hQ := differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1
  have hL := differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1
  exact (((differentiableOn_logPart _ _ _).add ((differentiableOn_const _).mul hQ)).add
    ((differentiableOn_const _).mul hL)).add (differentiableOn_const _)

/-- **The linear modes of the mean at the centre** (IG.tex (first)). -/
theorem deriv_firstH_zero (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    deriv (firstH e p s) 0 =
      -(I * ((2 / Real.sqrt p.q : ℝ) : ℂ) * cis (e.U s) +
          I * ((p.ρ / Real.sqrt p.q : ℝ) : ℂ) * cis (e.V s)) +
        ((p.b : ℂ) - I * p.a) * deriv (extQ e s) 0 + (I * p.σ) * deriv (extL e s) 0 := by
  have hQ : DifferentiableOn ℂ (extQ e s) (ball 0 1) :=
    differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1
  have hL : DifferentiableOn ℂ (extL e s) (ball 0 1) :=
    differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hlog : HasDerivAt (logPart (e.lifted p.ρ s) p.q p.C) _ 0 :=
    hasDerivAt_logPart_reciprocal p.q p.C (-e.U s) (-e.V s) p.ρ
  have h := ((hlog.add
    (((hQ.differentiableAt h0).hasDerivAt).const_mul ((p.b : ℂ) - I * p.a))).add
    (((hL.differentiableAt h0).hasDerivAt).const_mul (I * p.σ))).add_const
    ((p.b * s - π * p.σ : ℝ) : ℂ)
  have h' : HasDerivAt (firstH e p s) _ 0 := h
  rw [h'.deriv]
  simp only [neg_neg]
  ring

variable (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) {δ : ℝ} (hδ0 : 0 ≤ δ)
  (hδ : δ < 1) {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hf hδ hsupp in
theorem extMean_chart_ae (b : ℂ → ℝ) (hb : ∀ x, a x = 0 → b x = 0) :
    (fun w => e.extMean p s (chart (e.inv s) w) * b w) =ᵐ[volume]
      fun w => b w * (firstH e p s w).re := by
  have hne : ∀ᵐ w ∂(volume : Measure ℂ), w ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) 0)
    filter_upwards [this] with w hw using hw
  filter_upwards [hne] with w hw0
  by_cases hw1 : ‖w‖ < 1
  · rw [re_firstH, meanDisc_eq hf p ⟨mem_ball_zero_iff.2 hw1, hw0⟩, mul_comm]
  · have : b w = 0 := hb w (hsupp w (by linarith [not_lt.1 hw1]))
    rw [this, mul_zero, zero_mul]

include hf hδ0 hδ hac hsupp hrad in
/-- **The cosine mode of the mean in the disc chart.** -/
theorem integral_extMean_chart_re :
    ∫ w, e.extMean p s (chart (e.inv s) w) * (a w * w.re) =
      (deriv (firstH e p s) 0).re / 2 * ∫ w, a w * ‖w‖ ^ 2 := by
  rw [integral_congr_ae (extMean_chart_ae hf p hδ hsupp (fun w => a w * w.re)
    (fun x hx => by simp [hx]))]
  exact integral_re_mul_re hδ0 isOpen_ball (differentiableOn_firstH hf p)
    (closedBall_subset_ball hδ) hac hsupp hrad

include hf hδ0 hδ hac hsupp hrad in
/-- **The sine mode of the mean in the disc chart.** -/
theorem integral_extMean_chart_im :
    ∫ w, e.extMean p s (chart (e.inv s) w) * (a w * w.im) =
      -((deriv (firstH e p s) 0).im / 2) * ∫ w, a w * ‖w‖ ^ 2 := by
  rw [integral_congr_ae (extMean_chart_ae hf p hδ hsupp (fun w => a w * w.im)
    (fun x hx => by simp [hx]))]
  exact integral_im_mul_re hδ0 isOpen_ball (differentiableOn_firstH hf p)
    (closedBall_subset_ball hδ) hac hsupp hrad

include hf hδ0 hδ hac hsupp hrad in
/-- **The cosine mode against the pushed test.** -/
theorem integral_extMean_confPushTest_re (bP : LQGMetric.TestOn puncDisc)
    (hb : ∀ w, bP w = a w * w.re) :
    ∫ y, e.extMean p s y * (confPushTest (isConformalBijection_chart hf) bP) y =
      (deriv (firstH e p s) 0).re / 2 * ∫ w, a w * ‖w‖ ^ 2 := by
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  simp_rw [hb]
  exact integral_extMean_chart_re hf p hδ0 hδ hac hsupp hrad

include hf hδ0 hδ hac hsupp hrad in
/-- **The sine mode against the pushed test.** -/
theorem integral_extMean_confPushTest_im (bP : LQGMetric.TestOn puncDisc)
    (hb : ∀ w, bP w = a w * w.im) :
    ∫ y, e.extMean p s y * (confPushTest (isConformalBijection_chart hf) bP) y =
      -((deriv (firstH e p s) 0).im / 2) * ∫ w, a w * ‖w‖ ^ 2 := by
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  simp_rw [hb]
  exact integral_extMean_chart_im hf p hδ0 hδ hac hsupp hrad

end Chart

end IGBlueprint.Lib.N21_3
