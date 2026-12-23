import IGBlueprint.Lib.N24_1FinPot
import InteractingSLE.Spec.Sec5.Aux61ActTilt

/-!
# Node 24.1: the cutoff of the harmonic profile of the pole

`poleCut`: a smooth, odd, compactly supported function equal to the profile of the pole on the ball
of radius `3R`, when the pole has modulus larger than `8R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

theorem poleLog_conj {a w : ℂ} (h : ‖w‖ < ‖a‖) : poleLog a (conj w) = conj (poleLog (conj a) w) := by
  have hs : 1 - w / conj a ∈ Complex.slitPlane := slit_of_norm_lt (by rwa [Complex.norm_conj])
  unfold poleLog
  rw [← Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.1 hs).1]
  congr 1
  simp

theorem poleFun_conj (α b : ℝ) {a w : ℂ} (h : ‖w‖ < ‖a‖) :
    poleFun α b a (conj w) = -poleFun α b a w := by
  have h1 := poleLog_conj h
  have h2 := poleLog_conj (a := conj a) (w := w) (by rwa [Complex.norm_conj])
  rw [Complex.conj_conj] at h2
  unfold poleFun
  rw [h1, h2]
  simp
  ring

/-- The smooth radial cutoff: `1` on the ball of radius `3R`, `0` outside the ball of radius `4R`. -/
def chiR (R : ℝ) (w : ℂ) : ℝ := Real.smoothTransition ((16 * R ^ 2 - ‖w‖ ^ 2) / (7 * R ^ 2))

theorem chiR_smooth (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chiR R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem chiR_one {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ 3 * R) : chiR R w = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

theorem chiR_zero {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 4 * R ≤ ‖w‖) : chiR R w = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [norm_nonneg w]

theorem chiR_conj (R : ℝ) (w : ℂ) : chiR R (conj w) = chiR R w := by
  unfold chiR; rw [Complex.norm_conj]

/-- The cut profile. -/
def cutF (R α b : ℝ) (a : ℂ) (w : ℂ) : ℝ := chiR R w * poleFun α b a w

theorem analyticAt_poleLog {a w : ℂ} (h : ‖w‖ < ‖a‖) : AnalyticAt ℂ (poleLog a) w := by
  unfold poleLog
  exact (analyticAt_const.sub (analyticAt_id.div_const)).clog (slit_of_norm_lt h)

/-- The holomorphic function whose imaginary part is the profile. -/
def poleHol (α b : ℝ) (a w : ℂ) : ℂ :=
  (α : ℂ) * (poleLog a w + poleLog (conj a) w) + Complex.I * b * (poleLog a w - poleLog (conj a) w)

theorem analyticAt_poleHol (α b : ℝ) {a w : ℂ} (h : ‖w‖ < ‖a‖) : AnalyticAt ℂ (poleHol α b a) w := by
  have h1 := analyticAt_poleLog h
  have h2 := analyticAt_poleLog (a := conj a) (w := w) (by rwa [Complex.norm_conj])
  exact (analyticAt_const.mul (h1.add h2)).add (analyticAt_const.mul (h1.sub h2))

theorem contDiffAt_poleFun (α b : ℝ) {a w : ℂ} (h : ‖w‖ < ‖a‖) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (poleFun α b a) w := by
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (poleHol α b a) w :=
    ((analyticAt_poleHol α b h).contDiffAt).restrict_scalars ℝ
  exact Complex.imCLM.contDiff.contDiffAt.comp w h1

theorem laplacian_poleFun (α b : ℝ) {a w : ℂ} (h : ‖w‖ < ‖a‖) :
    Laplacian.laplacian (poleFun α b a) w = 0 := by
  have := (analyticAt_poleHol α b h).harmonicAt_im
  exact this.2.self_of_nhds

theorem cutF_smooth {R : ℝ} (hR : 0 < R) (α b : ℝ) {a : ℂ} (ha : 8 * R < ‖a‖) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutF R α b a) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : ‖w‖ < 8 * R
  · exact (chiR_smooth R).contDiffAt.mul (contDiffAt_poleFun α b (hw.trans ha))
  · have h0 : cutF R α b a =ᶠ[𝓝 w] fun _ => 0 := by
      have hopen : IsOpen {v : ℂ | 4 * R < ‖v‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show 4 * R < ‖w‖ by linarith [not_lt.1 hw])] with v hv
      rw [cutF, chiR_zero hR (le_of_lt hv), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem cutF_compact {R : ℝ} (hR : 0 < R) (α b : ℝ) (a : ℂ) : HasCompactSupport (cutF R α b a) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (4 * R)) fun w hw => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hw
  rw [cutF, chiR_zero hR hw.le, zero_mul]

theorem cutF_odd {R : ℝ} (hR : 0 < R) (α b : ℝ) {a : ℂ} (ha : 8 * R < ‖a‖) (w : ℂ) :
    cutF R α b a (conj w) = -cutF R α b a w := by
  unfold cutF
  rw [chiR_conj]
  by_cases hw : ‖w‖ < 8 * R
  · rw [poleFun_conj α b (hw.trans ha)]; ring
  · rw [chiR_zero hR (by linarith [not_lt.1 hw])]; ring

/-- The cutoff of the profile. -/
def poleCut (R α b : ℝ) (a : ℂ) (hR : 0 < R) (ha : 8 * R < ‖a‖) : CMCut where
  f := cutF R α b a
  smooth := cutF_smooth hR α b ha
  compact := cutF_compact hR α b a
  odd := cutF_odd hR α b ha

theorem poleCut_eq {R α b : ℝ} {a : ℂ} (hR : 0 < R) (ha : 8 * R < ‖a‖) {w : ℂ}
    (hw : ‖w‖ < 3 * R) : (poleCut R α b a hR ha).f w = poleFun α b a w := by
  show cutF R α b a w = _
  rw [cutF, chiR_one hR hw.le, one_mul]

theorem poleCut_dens {R α b : ℝ} {a : ℂ} (hR : 0 < R) (ha : 8 * R < ‖a‖) {w : ℂ}
    (hw : ‖w‖ < 3 * R) : QuantumZipper.K3.greenDensity (poleCut R α b a hR ha).f w = 0 := by
  have h0 : (poleCut R α b a hR ha).f =ᶠ[𝓝 w] poleFun α b a := by
    have hopen : IsOpen {v : ℂ | ‖v‖ < 3 * R} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hw] with v hv using poleCut_eq hR ha hv
  unfold QuantumZipper.K3.greenDensity
  rw [Filter.EventuallyEq.eq_of_nhds (InnerProductSpace.laplacian_congr_nhds h0),
    laplacian_poleFun α b (by linarith), mul_zero]

end IGBlueprint.Lib.N24_1Fin
