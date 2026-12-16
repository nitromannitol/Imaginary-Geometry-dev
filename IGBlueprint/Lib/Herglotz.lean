import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.OpenMapping

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib

/-! Schwarz integral formula and a Herglotz-type bound near a boundary arc where
the real part tends to zero. -/

theorem norm_circleAverage_le_avg {f : ℂ → ℂ} {c : ℂ} {R : ℝ} :
    ‖Real.circleAverage f c R‖ ≤ Real.circleAverage (fun z => ‖f z‖) c R := by
  rw [Real.circleAverage_def, Real.circleAverage_def, norm_smul, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 Real.two_pi_pos)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
    (inv_pos.2 Real.two_pi_pos).le

/-- **Schwarz integral formula** on a circle of radius `r < 1`, for `Q` holomorphic on the unit
disk with `Q 0` real. -/
theorem schwarz_formula {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (ball 0 1)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (h0 : (Q 0).im = 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    Q w = Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (((Q ζ).re : ℝ) : ℂ)) 0 r := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hdc : DiffContOnCl ℂ Q (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr0.ne']
    exact hQ.mono hsub
  have hQc : ContinuousOn Q (sphere 0 r) :=
    (hQ.mono (sphere_subset_closedBall.trans hsub)).continuousOn
  have habs : |r| = r := abs_of_pos hr0
  have hreint : CircleIntegrable (fun ζ => (Q ζ).re) 0 r :=
    ContinuousOn.circleIntegrable hr0.le (Complex.continuous_re.comp_continuousOn hQc)
  have hcint : CircleIntegrable (fun ζ => (((Q ζ).re : ℝ) : ℂ)) 0 r :=
    ContinuousOn.circleIntegrable hr0.le
      (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hQc))
  obtain ⟨S, hS⟩ : ∃ S : ℂ → ℂ, S = fun v =>
      Real.circleAverage (fun ζ => herglotzRieszKernel 0 v ζ • (((Q ζ).re : ℝ) : ℂ)) 0 r :=
    ⟨_, rfl⟩
  have hSv : ∀ v, S v =
      Real.circleAverage (fun ζ => herglotzRieszKernel 0 v ζ • (((Q ζ).re : ℝ) : ℂ)) 0 r :=
    fun v => by rw [hS]
  have hnot : ∀ v ∈ ball (0 : ℂ) r, v ∉ sphere (0 : ℂ) |r| := by
    intro v hv hs
    rw [habs, mem_sphere, dist_zero_right] at hs
    rw [mem_ball, dist_zero_right] at hv
    linarith
  have hSre : ∀ v ∈ ball (0 : ℂ) r, (S v).re = (Q v).re := by
    intro v hv
    rw [hSv, re_circleAverage_herglotzRieszKernel_smul hreint (hnot v hv)]
    have hP := hdc.circleAverage_re_herglotzRieszKernel_smul hv
    have hKc : ContinuousOn (herglotzRieszKernel 0 v) (sphere 0 |r|) :=
      continuousOn_herglotzRieszKernel_sphere (hnot v hv)
    rw [habs] at hKc
    have hint : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 v) • Q) 0 r :=
      ContinuousOn.circleIntegrable hr0.le
        ((Complex.continuous_re.comp_continuousOn hKc).smul hQc)
    have h2 := Complex.reCLM.circleAverage_comp_comm hint
    rw [hP] at h2
    rw [show (Q v).re = Complex.reCLM (Q v) from rfl, ← h2]
    congr 1
    funext ζ
    simp [Complex.smul_re]
  have hS0 : S 0 = Q 0 := by
    apply Complex.ext
    · exact hSre 0 (mem_ball_self hr0)
    · rw [h0, hSv]
      have hc : Real.circleAverage (fun ζ => herglotzRieszKernel 0 0 ζ • (((Q ζ).re : ℝ) : ℂ)) 0 r =
          Real.circleAverage (fun ζ => (((Q ζ).re : ℝ) : ℂ)) 0 r := by
        apply Real.circleAverage_congr_sphere
        intro ζ hζ
        have hz : ζ ≠ 0 := by
          rintro rfl
          rw [habs, mem_sphere, dist_self] at hζ
          linarith
        simp [herglotzRieszKernel_def, div_self hz]
      rw [hc]
      have h3 := Complex.imCLM.circleAverage_comp_comm hcint
      have h5 : Real.circleAverage (Complex.imCLM ∘ fun ζ => (((Q ζ).re : ℝ) : ℂ)) 0 r = 0 := by
        have : (Complex.imCLM ∘ fun ζ => (((Q ζ).re : ℝ) : ℂ)) = fun _ => (0 : ℝ) := by
          funext ζ
          simp
        rw [this, Real.circleAverage_const]
      rw [h5] at h3
      rw [← Complex.imCLM_apply]
      exact h3.symm
  have hQan : AnalyticOnNhd ℂ Q (ball 0 1) := hQ.analyticOnNhd isOpen_ball
  have hSan : AnalyticOnNhd ℂ S (sphere (0 : ℂ) |r|)ᶜ := by
    rw [hS]
    exact analyticOnNhd_circleAverage_herglotzRieszKernel_smul hcint
  have hDan : AnalyticOnNhd ℂ (fun v => Q v - S v) (ball 0 r) :=
    (hQan.mono (ball_subset_ball hr1.le)).sub (hSan.mono (fun v hv => hnot v hv))
  rw [← hSv]
  rcases hDan.is_constant_or_isOpen (convex_ball (0 : ℂ) r).isPreconnected with ⟨c, hc⟩ | hopen
  · have e1 : Q w - S w = Q 0 - S 0 := by rw [hc w hw, hc 0 (mem_ball_self hr0)]
    rw [hS0, sub_self] at e1
    exact sub_eq_zero.1 e1
  · exfalso
    have himg := hopen (ball 0 r) subset_rfl isOpen_ball
    have h0mem : (0 : ℂ) ∈ (fun v => Q v - S v) '' ball 0 r :=
      ⟨0, mem_ball_self hr0, by
        show Q 0 - S 0 = 0
        rw [hS0, sub_self]⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 himg 0 h0mem
    have hmem : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    obtain ⟨v, hv, hve⟩ := hball hmem
    have hre := congrArg Complex.re hve
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    rw [hSre v hv, sub_self] at hre
    linarith

theorem circleAverage_re_eq {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun ζ => (Q ζ).re) 0 r = (Q 0).re := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hdc : DiffContOnCl ℂ Q (ball 0 |r|) := by
    rw [abs_of_pos hr0]
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr0.ne']
    exact hQ.mono hsub
  have hQc : ContinuousOn Q (sphere 0 r) :=
    (hQ.mono (sphere_subset_closedBall.trans hsub)).continuousOn
  have h1 := Complex.reCLM.circleAverage_comp_comm (ContinuousOn.circleIntegrable hr0.le hQc)
  rw [hdc.circleAverage] at h1
  exact h1

/-- Herglotz-type bound: a holomorphic `Q` on the disk with `Q 0 = 1`, nonnegative real part,
and real part uniformly small near `p` close to the circle, is bounded by `2/ρ` on `ball p ρ`. -/
theorem herglotz_bound {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (ball 0 1)) (h0 : Q 0 = 1)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (Q z).re) {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : ∀ ε > 0, ∃ r₀ < 1, ∀ ξ ∈ ball (0 : ℂ) 1, ‖ξ - p‖ < 2 * ρ → r₀ < ‖ξ‖ →
      (Q ξ).re < ε)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hwp : ‖w - p‖ < ρ) : ‖Q w‖ ≤ 2 / ρ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  apply le_of_forall_pos_lt_add
  intro η hη
  obtain ⟨d, hde⟩ : ∃ d : ℝ, d = 1 - ‖w‖ := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hde]; linarith
  obtain ⟨r₀, hr₀1, hr₀⟩ := hsmall (η * d / 8) (by positivity)
  obtain ⟨r, hre'⟩ : ∃ r : ℝ, r = max ((r₀ + 1) / 2) ((1 + ‖w‖) / 2) := ⟨_, rfl⟩
  have hr1 : r < 1 := by
    rw [hre']
    exact max_lt (by linarith) (by linarith)
  have hrr₀ : r₀ < r := by
    rw [hre']
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrw : (1 + ‖w‖) / 2 ≤ r := by
    rw [hre']
    exact le_max_right _ _
  have hr0 : 0 < r := by linarith [norm_nonneg w]
  have hwr : w ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (by linarith)
  have hsub : sphere (0 : ℂ) r ⊆ ball 0 1 := fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ
    exact mem_ball_zero_iff.2 (by linarith)
  have hQc : ContinuousOn Q (sphere 0 r) := (hQ.mono hsub).continuousOn
  have hnot : w ∉ sphere (0 : ℂ) |r| := by
    intro hs
    rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at hs
    linarith
  have hKc : ContinuousOn (herglotzRieszKernel 0 w) (sphere 0 r) := by
    have := continuousOn_herglotzRieszKernel_sphere hnot
    rwa [abs_of_pos hr0] at this
  rw [schwarz_formula hQ hr0 hr1 (by rw [h0]; simp) hwr]
  refine norm_circleAverage_le_avg.trans_lt ?_
  have hmono : Real.circleAverage
      (fun ζ => ‖herglotzRieszKernel 0 w ζ • (((Q ζ).re : ℝ) : ℂ)‖) 0 r ≤
      Real.circleAverage (fun ζ => (2 / ρ) * (Q ζ).re + 4 / d * (η * d / 8)) 0 r := by
    apply Real.circleAverage_mono
    · exact ContinuousOn.circleIntegrable hr0.le (hKc.smul (Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_re.comp_continuousOn hQc))).norm
    · exact ContinuousOn.circleIntegrable hr0.le
        ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hQc)).add
          continuousOn_const)
    intro ζ hζ
    rw [abs_of_pos hr0] at hζ
    have hζn : ‖ζ‖ = r := mem_sphere_zero_iff_norm.1 hζ
    have hx := hre ζ (hsub hζ)
    have hdist : d / 2 ≤ ‖ζ - w‖ := by
      have := norm_sub_norm_le ζ w
      rw [hde]
      linarith
    have hpos : 0 < ‖ζ - w‖ := by linarith
    have hnum : ‖ζ + w‖ ≤ 2 := by
      have := norm_add_le ζ w
      linarith
    have hK : ‖herglotzRieszKernel 0 w ζ • (((Q ζ).re : ℝ) : ℂ)‖ ≤ 2 * (Q ζ).re / ‖ζ - w‖ := by
      rw [norm_smul, herglotzRieszKernel_def, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx]
      simp only [sub_zero]
      rw [norm_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hx) hpos.le
    have h8 : 0 ≤ 4 / d * (η * d / 8) := by positivity
    refine hK.trans ?_
    by_cases hnear : ‖ζ - p‖ < 2 * ρ
    · have hsm := hr₀ ζ (hsub hζ) hnear (by rw [hζn]; exact hrr₀)
      have e1 : 2 * (Q ζ).re / ‖ζ - w‖ ≤ 2 * (η * d / 8) / (d / 2) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity) hdist
      have e2 : 2 * (η * d / 8) / (d / 2) = 4 / d * (η * d / 8) := by
        field_simp
        norm_num
      have := mul_nonneg (div_nonneg zero_le_two hρ.le) hx
      linarith
    · push Not at hnear
      have hfar : ρ ≤ ‖ζ - w‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub ζ w p
        linarith
      have e1 : 2 * (Q ζ).re / ‖ζ - w‖ ≤ 2 * (Q ζ).re / ρ :=
        div_le_div_of_nonneg_left (by linarith) hρ hfar
      have e2 : 2 * (Q ζ).re / ρ = 2 / ρ * (Q ζ).re := by ring
      linarith
  refine lt_of_le_of_lt hmono ?_
  have hreint : CircleIntegrable (fun ζ => (Q ζ).re) 0 r :=
    ContinuousOn.circleIntegrable hr0.le (Complex.continuous_re.comp_continuousOn hQc)
  have hi1 : CircleIntegrable (fun ζ => 2 / ρ * (Q ζ).re) 0 r :=
    ContinuousOn.circleIntegrable hr0.le
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hQc))
  have hi2 : CircleIntegrable (fun _ : ℂ => 4 / d * (η * d / 8)) 0 r :=
    ContinuousOn.circleIntegrable hr0.le continuousOn_const
  rw [Real.circleAverage_fun_add hi1 hi2, Real.circleAverage_const]
  have hsm : Real.circleAverage (fun ζ => 2 / ρ * (Q ζ).re) 0 r = 2 / ρ * (Q 0).re := by
    have := Real.circleAverage_fun_smul (a := 2 / ρ) (f := fun ζ => (Q ζ).re) (c := 0) (R := r)
    simp only [smul_eq_mul] at this
    rw [this, circleAverage_re_eq hQ hr0 hr1]
  rw [hsm, h0, Complex.one_re]
  have e3 : 4 / d * (η * d / 8) = η / 2 := by field_simp; ring
  rw [e3]
  linarith

end IGBlueprint.Lib
