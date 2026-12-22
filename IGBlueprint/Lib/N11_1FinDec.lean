import IGBlueprint.Lib.N11_1FinMax
import IGBlueprint.Lib.N11_1FinRail

/-! # Node 11.1: decay of a harmonic function at a rail -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinMax (harm_max)
open IGBlueprint.Lib.N11_1FinRail (der_small)

namespace IGBlueprint.Lib.N11_1FinDec

/-- The upper half of a ball. -/
def hb (x r : ℝ) : Set ℂ := ball (x : ℂ) r ∩ {z | 0 < z.im}

theorem isOpen_hb (x r : ℝ) : IsOpen (hb x r) :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

def Qm (x r : ℝ) (z : ℂ) : ℂ := (z - x - r) / (z - x + r)

theorem den_ne {x r : ℝ} {z : ℂ} (hz : 0 < z.im) : z - x + r ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem Qm_form {x r : ℝ} {z : ℂ} (_hz : 0 < z.im) :
    (Qm x r z).re = (‖z - x‖ ^ 2 - r ^ 2) / ‖z - x + r‖ ^ 2 ∧
    (Qm x r z).im = 2 * r * z.im / ‖z - x + r‖ ^ 2 := by
  have h1 : ‖z - x‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [Qm, Complex.div_re, Complex.div_im, Complex.normSq_eq_norm_sq, ← add_div, ← sub_div, h1]
  constructor <;> congr 1 <;> simp <;> ring

/-- Harmonic measure of the half circle. -/
def Sm (x r : ℝ) (z : ℂ) : ℝ := 2 - 2 / Real.pi * (Qm x r z).arg

theorem Qm_im_pos {x r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.im) : 0 < (Qm x r z).im := by
  rw [(Qm_form hz).2]
  have := norm_pos_iff.2 (den_ne (x := x) (r := r) hz)
  positivity

theorem Sm_nonneg {x r : ℝ} (z : ℂ) : 0 ≤ Sm x r z := by
  have h1 := Complex.arg_le_pi (Qm x r z)
  have h2 : 2 / Real.pi * (Qm x r z).arg ≤ 2 / Real.pi * Real.pi :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at h2
  rw [Sm]
  linarith

theorem Qm_an {x r : ℝ} {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (Qm x r) z := by
  unfold Qm
  exact ((analyticAt_id.sub analyticAt_const).sub analyticAt_const).div
    ((analyticAt_id.sub analyticAt_const).add analyticAt_const) (den_ne hz)

theorem Sm_harm {x r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.im) : HarmonicAt (Sm x r) z := by
  have h1 : AnalyticAt ℂ (fun w => Complex.log (Qm x r w)) z :=
    (Qm_an hz).clog (Complex.mem_slitPlane_iff.2 (Or.inr (Qm_im_pos hr hz).ne'))
  have h2 := (harmonicAt_const (x := z) (2 : ℝ)).sub (h1.harmonicAt_im.const_smul (c := 2 / Real.pi))
  have h3 : Sm x r = (fun _ => 2) - (2 / Real.pi) • fun w => (Complex.log (Qm x r w)).im := by
    funext w
    simp [Sm, Complex.log_im]
  rw [h3]
  exact h2

theorem Sm_circle {x r : ℝ} {z : ℂ} (hz : 0 < z.im) (hc : ‖z - x‖ = r) :
    1 ≤ Sm x r z := by
  have h1 : 0 ≤ (Qm x r z).re := by
    rw [(Qm_form hz).1, hc, sub_self, zero_div]
  have h2 := le_of_abs_le (Complex.abs_arg_le_pi_div_two_iff.2 h1)
  have h3 : 2 / Real.pi * (Qm x r z).arg ≤ 2 / Real.pi * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
  rw [Sm]
  linarith

theorem Sm_mid {x r y : ℝ} (hr : 0 < r) (hy : 0 < y) (hyr : y ≤ r / 4) :
    Sm x r (x + y * Complex.I) ≤ 2 * y / r := by
  set z : ℂ := x + y * Complex.I with hz
  have hzi : 0 < z.im := by simpa [hz] using hy
  have h1 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (Qm_im_pos (x := x) hr hzi)
  set s : ℂ := -(2 * y * Complex.I) / (z - x + r) with hs
  have hne := den_ne (x := x) (r := r) hzi
  have h2 : -Qm x r z = 1 + s := by
    rw [Qm, hs]
    field_simp
    rw [hz]
    ring
  have h3 : r ≤ ‖z - x + r‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hz]
  have h4 : ‖s‖ ≤ 2 * y / r := by
    rw [hs, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by positivity) hr h3
  have h5 : 2 * y / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]
    linarith
  have h6 := Complex.norm_log_one_add_half_le_self (h4.trans h5)
  have h7 := (Complex.abs_im_le_norm (Complex.log (1 + s))).trans h6
  rw [Complex.log_im, ← h2, h1] at h7
  have h8 := (abs_le.1 h7).1
  have h9 : (Qm x r z).arg ≥ Real.pi - 3 / 2 * (2 * y / r) := by linarith
  have h10 : 2 / Real.pi * (Real.pi - 3 / 2 * (2 * y / r)) ≤ 2 / Real.pi * (Qm x r z).arg :=
    mul_le_mul_of_nonneg_left h9 (by positivity)
  have h11 : 2 / Real.pi * (Real.pi - 3 / 2 * (2 * y / r)) = 2 - 3 / Real.pi * (2 * y / r) := by
    field_simp
  have h12 : 3 / Real.pi * (2 * y / r) ≤ 2 * y / r := by
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one Real.pi_pos]
    exact Real.pi_gt_three.le
  rw [Sm]
  linarith

/-- **Linear decay at a real point.** -/
theorem decay {x r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (hb x r))
    (hb1 : ∀ z ∈ hb x r, u z ≤ B)
    (h0 : ∀ t : ℝ, |t - x| ≤ r → Tendsto u (𝓝[hb x r] (t : ℂ)) (𝓝 0)) {y : ℝ} (hy : 0 < y)
    (hyr : y < r) : u (x + y * Complex.I) ≤ 4 * B * y / r := by
  have hz : ((x : ℂ) + y * Complex.I) ∈ hb x r := by
    refine ⟨?_, by simpa using hy⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    exact hyr
  rcases le_or_gt y (r / 4) with hy4 | hy4
  · have hharm : HarmonicOnNhd (fun z => u z - B * Sm x r z) (hb x r) := fun z hz =>
      (hu z hz).sub ((Sm_harm hr hz.2).const_smul (c := B))
    have h1 := harm_max (isOpen_hb x r) (isBounded_ball.subset inter_subset_left) hharm
      (fun p hp η hη => ?_) _ hz
    · have h2 := Sm_mid (x := x) hr hy hy4
      have h3 : B * Sm x r (x + y * Complex.I) ≤ B * (2 * y / r) := mul_le_mul_of_nonneg_left h2 hB
      have h4 : B * (2 * y / r) ≤ 4 * B * y / r := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hr.le
        nlinarith [mul_nonneg hB hy.le]
      linarith
    · have hpc : ‖p - x‖ ≤ r := by
        have h2 : p ∈ closedBall (x : ℂ) r :=
          closure_ball_subset_closedBall (closure_mono inter_subset_left hp.1)
        rwa [mem_closedBall, dist_eq_norm] at h2
      have hpi : 0 ≤ p.im := by
        have h2 : p ∈ closure {z : ℂ | 0 < z.im} := closure_mono inter_subset_right hp.1
        exact closure_minimal (s := {z : ℂ | 0 < z.im}) (t := {z : ℂ | 0 ≤ z.im})
          (fun z hz => le_of_lt (show 0 < z.im from hz))
          (isClosed_le continuous_const Complex.continuous_im) h2
      rcases eq_or_lt_of_le hpi with h2 | h2
      · have hpr : p = (p.re : ℂ) := Complex.ext rfl (by simpa using h2.symm)
        have h3 := h0 p.re (by
          rw [hpr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hpc
          simpa using hpc)
        rw [← hpr] at h3
        filter_upwards [h3.eventually (gt_mem_nhds hη)] with z hz
        have := mul_nonneg hB (Sm_nonneg (x := x) (r := r) z)
        linarith
      · have hcirc : ‖p - x‖ = r := by
          refine le_antisymm hpc (not_lt.1 fun hlt => hp.2 ?_)
          rw [(isOpen_hb x r).interior_eq]
          exact ⟨by rwa [mem_ball, dist_eq_norm], h2⟩
        have h3 : ContinuousAt (fun z => B * Sm x r z) p :=
          continuousAt_const.mul (Sm_harm hr h2).1.continuousAt
        have h4 : B - η < B * Sm x r p := by
          have := mul_le_mul_of_nonneg_left (Sm_circle (x := x) h2 hcirc) hB
          linarith
        filter_upwards [nhdsWithin_le_nhds (h3.eventually (lt_mem_nhds h4)), self_mem_nhdsWithin]
          with z hz hzO
        linarith [hb1 z hzO]
  · refine (hb1 _ hz).trans ?_
    rw [le_div_iff₀ hr]
    nlinarith

/-- The gradient of a bounded harmonic function on a ball. -/
theorem grad_ball {u : ℂ → ℝ} {z : ℂ} {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (hu : HarmonicOnNhd u (ball z r)) (hb1 : ∀ w ∈ ball z r, |u w| ≤ B) :
    ‖fderiv ℝ u z‖ ≤ 8 * B / r := by
  obtain ⟨f, hf, he⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have h1 := der_small (f := fun w => Complex.I * f w) hr hB
    ((differentiableOn_const _).mul hf.differentiableOn) fun w hw => by
      have h2 : (Complex.I * f w).im = u w := by
        rw [Complex.I_mul_im]
        exact he hw
      rw [h2]
      exact hb1 w hw
  have hd : HasDerivAt f (deriv f z) z := (hf z (mem_ball_self hr)).differentiableAt.hasDerivAt
  rw [(hd.const_mul Complex.I).deriv, norm_mul, Complex.norm_I, one_mul] at h1
  have h3 : u =ᶠ[𝓝 z] fun w => (f w).re :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) fun w hw => (he hw).symm
  have h4 : HasFDerivAt (fun w => (f w).re)
      (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
  rw [h3.fderiv_eq, h4.fderiv]
  refine le_trans ?_ h1
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  simp [mul_comm]

end IGBlueprint.Lib.N11_1FinDec
