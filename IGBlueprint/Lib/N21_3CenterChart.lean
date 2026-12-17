import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.N21_3GreenRad
import IGBlueprint.Lib.RadialFlow
import SupercriticalConformalCovariance.ZBConformal.Pullback

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory
open scoped Real

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open InnerProductSpace (HarmonicOnNhd HarmonicAt)

/-! # Node 21.3: the mean at the centre

In the disc chart `w ↦ F(w)` of the exterior map at capacity time `s`, the regular mean
`extMean e p s (F w)` extends across `w = 0` to a harmonic function `meanDisc e p s` on `𝔻`
(`harmonicOnNhd_meanDisc`, `meanDisc_eq`) with value at the centre

  `N_s = harmonic(lifted)(0) + b s − π σ`        (`meanDisc_zero`; IG.tex (center)),

the chart terms being real and imaginary parts of the exterior logarithms, which extend
holomorphically across `0` with value `0` (`differentiableOn_extDisc`). Hence, for a radial test
`a` on the punctured disc, by the mean value property and conformal substitution
(`integral_extMean_confPushTest`):

  `∫ extMean e p s · confPushTest(F) a = N_s ∫ a`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

theorem harmonicAt_const (c : ℝ) (z : ℂ) : HarmonicAt (fun _ : ℂ => c) z :=
  (analyticAt_const (v := (c : ℂ))).harmonicAt_re

theorem harmonicAt_const_mul {f : ℂ → ℝ} {z : ℂ} (h : HarmonicAt f z) (c : ℝ) :
    HarmonicAt (fun w => c * f w) z :=
  h.const_smul (c := c)

theorem harmonicAt_arg_one_sub {c : ℂ} (hc : ‖c‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HarmonicAt (fun w => (1 - w * c).arg) z := by
  have hmem : 1 - z * c ∈ Complex.slitPlane := by
    have h := Complex.mem_slitPlane_of_norm_lt_one (z := -(z * c)) (by
      rw [norm_neg, norm_mul, hc, mul_one]; exact mem_ball_zero_iff.1 hz)
    rwa [← sub_eq_add_neg] at h
  have hin : AnalyticAt ℂ (fun w : ℂ => 1 - w * c) z := by fun_prop
  have ha := AnalyticAt.comp (g := Complex.log) (f := fun w : ℂ => 1 - w * c)
    (analyticAt_clog hmem) hin
  have h := ha.harmonicAt_im
  simp only [Function.comp_def, Complex.log_im] at h
  exact h

theorem harmonicAt_sum {ι : Type} (S : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (h : ∀ i ∈ S, HarmonicAt (f i) z) : HarmonicAt (fun w => ∑ i ∈ S, f i w) z := by
  have he : (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, f i := by
    funext w; rw [Finset.sum_apply]
  rw [he]
  exact Finset.sum_induction _ (fun g => HarmonicAt g z) (fun _ _ => HarmonicAt.add)
    (harmonicAt_const 0 z) h

/-- **The boundary-value part of the mean is harmonic in the disc.** -/
theorem harmonicOnNhd_harmonic (a : CircleWord) (q C : ℝ) :
    HarmonicOnNhd (a.harmonic q C) (ball 0 1) := by
  intro z hz
  unfold CircleWord.harmonic
  refine (((harmonicAt_const _ z).sub
    (harmonicAt_const_mul (harmonicAt_arg_one_sub (Lib.norm_cis _) hz) _)).sub
    (harmonicAt_sum _ fun i _ =>
      harmonicAt_const_mul (harmonicAt_arg_one_sub (Lib.norm_cis _) hz) _))

/-- **Conformal push preserves mass**, hence resonance. -/
theorem mass_confPushTest {φ : ℂ → ℂ} {U V : TopologicalSpace.Opens ℂ}
    (hφ : IsConformalBijection φ U V) (ψ : LQGMetric.TestOn U) :
    mass (confPushTest hφ ψ) = mass ψ := by
  have h := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hφ ψ
    (fun _ => 1)
  simp only [one_mul] at h
  exact h

theorem resonant_confPushTest {r : ℝ} {φ : ℂ → ℂ} {U V : TopologicalSpace.Opens ℂ}
    (hφ : IsConformalBijection φ U V) {ψ : LQGMetric.TestOn U} (hψ : resonant r ψ) :
    resonant r (confPushTest hφ ψ) := by
  obtain ⟨n, hn⟩ := hψ
  exact ⟨n, by rw [mass_confPushTest]; exact hn⟩

section Chart

variable {e : PlaneRay} {s : ℝ}

/-- **The chart tends to infinity at the centre.** -/
theorem tendsto_chart (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    Tendsto (chart (e.inv s)) (𝓝[≠] 0) (cocompact ℂ) := by
  have h0 := zero_mem_trace e s
  have hgc : ContinuousAt (recipChart (e.inv s)) 0 :=
    (differentiableAt_chartRecip_zero hf).continuousAt
  have hball : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ (puncDisc : Set ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
      with w hw hw0 using ⟨hw, hw0⟩
  have hg : Tendsto (recipChart (e.inv s)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hgc.tendsto
      rw [recipChart_zero hf] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hball] with w hw using recipChart_ne_zero hf h0 hw
  have hinv := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).comp hg
  rw [Metric.cobounded_eq_cocompact] at hinv
  refine hinv.congr' ?_
  filter_upwards [hball] with w hw
  show (recipChart (e.inv s) w)⁻¹ = chart (e.inv s) w
  rw [recipChart_eq hf hw, inv_inv]

/-- The extension across the centre of `G ∘ F`. -/
def extDisc (e : PlaneRay) (s : ℝ) (G : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (G ∘ chart (e.inv s)) 0 0

theorem extDisc_of_ne (G : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    extDisc e s G w = G (chart (e.inv s) w) := by
  rw [extDisc, Function.update_of_ne hw]; rfl

theorem extDisc_zero (G : ℂ → ℂ) : extDisc e s G 0 = 0 := by
  rw [extDisc, Function.update_self]

/-- **Removable singularity at the centre.** -/
theorem differentiableOn_extDisc (hf : reciprocalDisk (e.trace s) s (e.inv s)) {G : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ G (e.exterior s)) (hGt : Tendsto G (cocompact ℂ) (𝓝 0)) :
    DifferentiableOn ℂ (extDisc e s G) (ball 0 1) := by
  have hF := isConformalBijection_chart hf
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 one_pos)).1 ⟨?_, ?_⟩
  · have hd : DifferentiableOn ℂ (G ∘ chart (e.inv s)) (puncDisc : Set ℂ) :=
      hGd.comp hF.1 hF.2.mapsTo
    refine hd.congr fun w hw => ?_
    exact extDisc_of_ne G hw.2
  · rw [extDisc, continuousAt_update_same]
    exact hGt.comp (tendsto_chart hf)

/-- The chart terms in the disc. -/
def extQ (e : PlaneRay) (s : ℝ) : ℂ → ℂ :=
  extDisc e s (e.extLog s (fun x => x * e.jCoord s x / Real.exp s))

def extL (e : PlaneRay) (s : ℝ) : ℂ → ℂ :=
  extDisc e s (e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s))

/-- **The regular mean in the disc chart**, extended across the centre. -/
def meanDisc (e : PlaneRay) (p : Seed) (s : ℝ) (w : ℂ) : ℝ :=
  (e.lifted p.ρ s).harmonic p.q p.C w +
    (p.a * (extQ e s w).im - p.σ * (extL e s w).im + p.b * (extQ e s w).re + p.b * s - π * p.σ)

theorem harmonicOnNhd_meanDisc (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    HarmonicOnNhd (meanDisc e p s) (ball 0 1) := by
  have hQ := differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1
  have hL := differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1
  intro z hz
  have hQa : AnalyticAt ℂ (extQ e s) z := hQ.analyticAt (isOpen_ball.mem_nhds hz)
  have hLa : AnalyticAt ℂ (extL e s) z := hL.analyticAt (isOpen_ball.mem_nhds hz)
  exact (harmonicOnNhd_harmonic _ _ _ z hz).add
    (((((harmonicAt_const_mul hQa.harmonicAt_im _).sub
      (harmonicAt_const_mul hLa.harmonicAt_im _)).add
      (harmonicAt_const_mul hQa.harmonicAt_re _)).add (harmonicAt_const _ z)).sub
      (harmonicAt_const _ z))

theorem meanDisc_eq (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) {w : ℂ}
    (hw : w ∈ (puncDisc : Set ℂ)) : meanDisc e p s w = e.extMean p s (chart (e.inv s) w) := by
  simp only [meanDisc, extQ, extL, extDisc_of_ne _ hw.2, PlaneRay.extMean, PlaneRay.chartTerm,
    jCoord_chart hf hw]

/-- **The mean at the centre** (IG.tex (center)). -/
theorem meanDisc_zero (p : Seed) :
    meanDisc e p s 0 = (e.lifted p.ρ s).harmonic p.q p.C 0 + p.b * s - π * p.σ := by
  simp only [meanDisc, extQ, extL, extDisc_zero, Complex.zero_im, Complex.zero_re, mul_zero,
    sub_zero, add_zero, zero_add]
  ring

theorem lifted_harmonic_zero (p : Seed) :
    (e.lifted p.ρ s).harmonic p.q p.C 0 =
      p.C - 1 / Real.sqrt p.q * (-e.U s) - p.ρ / (2 * Real.sqrt p.q) * (-e.V s) :=
  harmonic_reciprocal_zero p.q p.C (-e.U s) (-e.V s) p.ρ

/-- **The mean against a radial test in the disc chart.** -/
theorem integral_extMean_chart (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    {δ : ℝ} (hδ : δ < 1) {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) :
    ∫ w, e.extMean p s (chart (e.inv s) w) * a w =
      ((e.lifted p.ρ s).harmonic p.q p.C 0 + p.b * s - π * p.σ) * ∫ w, a w := by
  have hne : ∀ᵐ w ∂(volume : Measure ℂ), w ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) 0)
    filter_upwards [this] with w hw using hw
  have hcongr : ∀ᵐ w ∂(volume : Measure ℂ),
      e.extMean p s (chart (e.inv s) w) * a w = meanDisc e p s w * a w := by
    filter_upwards [hne] with w hw0
    by_cases hw1 : ‖w‖ < 1
    · rw [meanDisc_eq hf p ⟨mem_ball_zero_iff.2 hw1, hw0⟩]
    · have : a w = 0 := hsupp w (by linarith [not_lt.1 hw1])
      rw [this, mul_zero, mul_zero]
  rw [integral_congr_ae hcongr, ← meanDisc_zero (e := e) (s := s) p]
  refine integral_mul_radial isOpen_ball (harmonicOnNhd_meanDisc hf p)
    (closedBall_subset_ball hδ) hac (fun x hx => hsupp x (by rwa [sub_zero] at hx))
    (fun c y => by simp only [zero_add]; exact hrad c y)

/-- **The mean at the centre against the pushed radial test.** -/
theorem integral_extMean_confPushTest (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    {δ : ℝ} (hδ : δ < 1) (aP : LQGMetric.TestOn puncDisc) (hsupp : ∀ x, δ < ‖x‖ → aP x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), aP (c * y) = aP y) :
    ∫ y, e.extMean p s y * (confPushTest (isConformalBijection_chart hf) aP) y =
      ((e.lifted p.ρ s).harmonic p.q p.C 0 + p.b * s - π * p.σ) * ∫ w, aP w := by
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  exact integral_extMean_chart hf p hδ aP.contDiff.continuous hsupp hrad

end Chart

end IGBlueprint.Lib.N21_3
