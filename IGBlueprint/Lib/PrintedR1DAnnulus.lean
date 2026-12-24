import InteractingSLE.WangWu.Singular
import InteractingSLE.Spec.Sec6.Prop61BGlobal
import LQGMetric.Complex.HarmonicComp
import LQGMetric.Complex.JordanMap
import QuantumZipper.Proofs.Complex.HoloLog

/-!
# R1D: components of the complement of the stopped lines with holes, without a map onto an annulus

`V` is open in the plane, `u` is harmonic on `V`. Near each complementary continuum of `V` there is a holomorphic
chart on a collar `r < |w| < 1` with the continuum at the circle. In a chart `u` grows logarithmically and tends to
zero at every point of the circle off a finite set; then `u = 0` (`eqOn_zero_of_collar_charts`). Any number of holes.

`exists_collar_chart` gives the chart at a continuum `K`: a conformal map of the disc, or of the punctured disc, onto
the component of the complement of `K`, together with the transfer of the growth bound to the chart.

The local lemma `collar_tendsto_zero` splits the function on the collar into a part harmonic on the disc and a part
harmonic outside a smaller circle (Laurent), and reduces to `eqOn_zero_of_log_growth`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped Real

namespace IGBlueprint.PrintedIV

open SupercriticalConformalCovariance (IsConformalBijection)

/-- Points of the plane whose norm lies in an interval of positive numbers form a preconnected set. -/
private lemma r1d_isPreconnected_norm {s : Set ℝ} (hs : IsPreconnected s) (h0 : s ⊆ Ioi 0) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ s} := by
  have e : {z : ℂ | ‖z‖ ∈ s} = (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (s ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
      have : ‖(a : ℂ) * exp (b * I)‖ = a := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (le_of_lt (h0 ha))]
      show _ ∈ s
      rw [this]; exact ha
  rw [e]
  exact (hs.prod isPreconnected_univ).image _ (by fun_prop)

/-- Differentiation of a circle integral of a logarithm. -/
private lemma r1d_hasDerivAt_logInt {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) {h a : ℂ → ℂ}
    (hh : ContinuousOn h (sphere 0 s)) (ha : ContinuousOn a (sphere 0 s))
    (haA : ∀ z ∈ sphere (0 : ℂ) s, ‖a z‖ ≤ A) {ζ : ℂ} (hζ : A * ‖ζ‖ < 1) :
    HasDerivAt (fun x => ∮ z in C(0, s), h z * log (1 - a z * x))
      (∮ z in C(0, s), h z * (-(a z) / (1 - a z * ζ))) ζ := by
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ > 0, A * (‖ζ‖ + δ) < 1 := by
    refine ⟨(1 - A * ‖ζ‖) / (2 * (A + 1)), div_pos (by linarith) (by linarith), ?_⟩
    have : A * ((1 - A * ‖ζ‖) / (2 * (A + 1))) ≤ (1 - A * ‖ζ‖) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) two_pos]
      nlinarith
    rw [mul_add]; linarith
  have hmem : ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun θ => circleMap_mem_sphere 0 hs θ
  have hhc : Continuous fun θ => h (circleMap 0 s θ) := hh.comp_continuous (continuous_circleMap 0 s) hmem
  have hac : Continuous fun θ => a (circleMap 0 s θ) := ha.comp_continuous (continuous_circleMap 0 s) hmem
  have hlt : ∀ x ∈ ball ζ δ, ∀ θ, ‖a (circleMap 0 s θ) * x‖ ≤ A * (‖ζ‖ + δ) := by
    intro x hx θ
    rw [norm_mul]
    refine mul_le_mul (haA _ (hmem θ)) ?_ (norm_nonneg _) hA
    have := norm_le_norm_add_norm_sub' x ζ
    rw [mem_ball, dist_eq_norm] at hx
    linarith
  have hre : ∀ x ∈ ball ζ δ, ∀ θ, 1 - a (circleMap 0 s θ) * x ∈ slitPlane := by
    intro x hx θ
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have := (re_le_norm (a (circleMap 0 s θ) * x)).trans (hlt x hx θ)
    rw [sub_re, one_re]; linarith
  have hne : ∀ x ∈ ball ζ δ, ∀ θ, 1 - a (circleMap 0 s θ) * x ≠ 0 := fun x hx θ =>
    slitPlane_ne_zero (hre x hx θ)
  have hcont : ∀ x ∈ ball ζ δ, Continuous fun θ => deriv (circleMap 0 s) θ •
      (h (circleMap 0 s θ) * log (1 - a (circleMap 0 s θ) * x)) := by
    intro x hx
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 s).mul continuous_const).smul
      (hhc.mul ((continuous_const.sub (hac.mul continuous_const)).clog (hre x hx)))
  have hcont' : Continuous fun θ => deriv (circleMap 0 s) θ •
      (h (circleMap 0 s θ) * (-(a (circleMap 0 s θ)) / (1 - a (circleMap 0 s θ) * ζ))) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 s).mul continuous_const).smul
      (hhc.mul (hac.neg.div (continuous_const.sub (hac.mul continuous_const)) (hne ζ (mem_ball_self hδ))))
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) s).exists_bound_of_continuousOn hh
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (x₀ := ζ)
    (F := fun x θ => deriv (circleMap 0 s) θ • (h (circleMap 0 s θ) * log (1 - a (circleMap 0 s θ) * x)))
    (F' := fun x θ => deriv (circleMap 0 s) θ •
      (h (circleMap 0 s θ) * (-(a (circleMap 0 s θ)) / (1 - a (circleMap 0 s θ) * x))))
    (bound := fun _ => s * (B * (A / (1 - A * (‖ζ‖ + δ))))) (s := ball ζ δ) (ball_mem_nhds ζ hδ) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [ball_mem_nhds ζ hδ] with x hx
    exact (hcont x hx).aestronglyMeasurable
  · exact (hcont ζ (mem_ball_self hδ)).intervalIntegrable _ _
  · exact hcont'.aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ x hx => ?_
    have h1 : 1 - A * (‖ζ‖ + δ) ≤ ‖1 - a (circleMap 0 s θ) * x‖ := by
      have := norm_sub_norm_le (1 : ℂ) (a (circleMap 0 s θ) * x)
      rw [norm_one] at this
      have := hlt x hx θ
      linarith
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (hmem θ))
    rw [norm_smul, norm_mul, norm_div, norm_neg, deriv_circleMap, norm_mul, norm_I, mul_one,
      norm_circleMap_zero, abs_of_nonneg hs]
    refine mul_le_mul_of_nonneg_left ?_ hs
    refine mul_le_mul (hB _ (hmem θ)) ?_ (by positivity) hB0
    exact div_le_div₀ hA (haA _ (hmem θ)) (by linarith) h1
  · refine Eventually.of_forall fun θ _ x hx => ?_
    have h1 : HasDerivAt (fun x => 1 - a (circleMap 0 s θ) * x) (-(a (circleMap 0 s θ))) x := by
      simpa using ((hasDerivAt_id x).const_mul (a (circleMap 0 s θ))).const_sub 1
    exact ((h1.clog (hre x hx θ)).const_mul (h (circleMap 0 s θ))).const_smul (deriv (circleMap 0 s) θ)

/-- Cauchy's formula on an annulus. -/
private lemma r1d_cauchy_annulus {h : ℂ → ℂ} {ρ R : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw1 : ρ < ‖w‖) (hw2 : ‖w‖ < R)
    (hd : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ h z) :
    (∮ z in C(0, R), h z / (z - w)) - (∮ z in C(0, ρ), h z / (z - w)) = 2 * π * I * h w := by
  have hR : 0 < R := hρ.trans (hw1.trans hw2)
  have hwd := hd w hw1.le hw2.le
  have hdsl : ∀ z : ℂ, ρ ≤ ‖z‖ → ‖z‖ ≤ R → ContinuousAt (dslope h w) z := by
    intro z h1 h2
    rcases eq_or_ne z w with rfl | hz
    · exact continuousAt_dslope_same.2 hwd
    · exact (continuousAt_dslope_of_ne hz).2 (hd z h1 h2).continuousAt
  have key := circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0) hρ (hw1.trans hw2).le
    (f := dslope h w) (s := {w}) (countable_singleton w) (by
      intro z hz
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact (hdsl z hz.2 hz.1).continuousWithinAt) (by
      rintro z ⟨hz, hzw⟩
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hz
      exact (differentiableAt_dslope_of_ne (by simpa using hzw)).2 (hd z hz.2.le hz.1.le))
  have hcirc : ∀ s : ℝ, 0 < s → ρ ≤ s → s ≤ R → s ≠ ‖w‖ →
      (∮ z in C(0, s), dslope h w z)
        = (∮ z in C(0, s), h z / (z - w)) - h w * ∮ z in C(0, s), (z - w)⁻¹ := by
    intro s hs h1 h2 hsw
    have hz : ∀ z ∈ sphere (0 : ℂ) s, z - w ≠ 0 := by
      intro z hz he
      rw [sub_eq_zero] at he
      exact hsw (by rw [← he]; exact (mem_sphere_zero_iff_norm.1 hz).symm)
    have hci1 : CircleIntegrable (fun z => h z / (z - w)) 0 s := by
      refine ContinuousOn.circleIntegrable hs.le (ContinuousOn.div ?_ (by fun_prop) hz)
      intro z hz'
      rw [mem_sphere_zero_iff_norm] at hz'
      exact (hd z (hz' ▸ h1) (hz' ▸ h2)).continuousAt.continuousWithinAt
    have hci2 : CircleIntegrable (fun z => h w * (z - w)⁻¹) 0 s :=
      ContinuousOn.circleIntegrable hs.le (continuousOn_const.mul ((by fun_prop : ContinuousOn
        (fun z : ℂ => z - w) (sphere 0 s)).inv₀ hz))
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hci1 hci2]
    refine circleIntegral.integral_congr hs.le fun z hz' => ?_
    have hzw : z ≠ w := sub_ne_zero.1 (hz z hz')
    rw [dslope_of_ne _ hzw, slope_def_field]
    ring
  rw [hcirc R hR (hw1.trans hw2).le le_rfl hw2.ne', hcirc ρ hρ le_rfl (hw1.trans hw2).le hw1.ne] at key
  have h1 : (∮ z in C(0, R), (z - w)⁻¹) = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hw2)
  have h2 : (∮ z in C(0, ρ), (z - w)⁻¹) = 0 := by
    have hz : ∀ z ∈ closedBall (0 : ℂ) ρ, z - w ≠ 0 := by
      intro z hz he
      rw [sub_eq_zero] at he
      rw [he, mem_closedBall_zero_iff] at hz
      exact absurd hz (not_le.2 hw1)
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty
      ((by fun_prop : ContinuousOn (fun z : ℂ => z - w) (closedBall 0 ρ)).inv₀ hz) fun z hz' => ?_
    exact (differentiableAt_id.sub_const w).inv (hz z (ball_subset_closedBall hz'.1))
  rw [h1, h2, mul_zero, sub_zero] at key
  linear_combination key

/-- The flux integral of a harmonic function over a circle is purely imaginary. -/
private lemma r1d_re_flux {v : ℂ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hv : ∀ z ∈ sphere (0 : ℂ) s, HarmonicAt v z)
    (hci : CircleIntegrable (fun z => (fderiv ℝ v z 1 : ℂ) - I * (fderiv ℝ v z I)) 0 s) :
    (∮ z in C(0, s), ((fderiv ℝ v z 1 : ℂ) - I * (fderiv ℝ v z I))).re = 0 := by
  have hmem : ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun θ => circleMap_mem_sphere 0 hs θ
  have hint : IntervalIntegrable (fun θ => deriv (circleMap 0 s) θ •
      ((fderiv ℝ v (circleMap 0 s θ) 1 : ℂ) - I * (fderiv ℝ v (circleMap 0 s θ) I))) MeasureTheory.volume 0 (2 * π) :=
    hci.out
  have hre : ∀ θ, (deriv (circleMap 0 s) θ •
      ((fderiv ℝ v (circleMap 0 s θ) 1 : ℂ) - I * (fderiv ℝ v (circleMap 0 s θ) I))).re
      = fderiv ℝ v (circleMap 0 s θ) (deriv (circleMap 0 s) θ) := by
    intro θ
    rw [deriv_circleMap]
    set m := circleMap 0 s θ with hm
    have : m * I = (-m.im) • (1 : ℂ) + m.re • I := by
      apply Complex.ext <;> simp
    conv_rhs => rw [this, map_add, map_smul, map_smul]
    simp [mul_re, mul_im]
  have hder : ∀ θ, HasDerivAt (fun θ => v (circleMap 0 s θ))
      (fderiv ℝ v (circleMap 0 s θ) (deriv (circleMap 0 s) θ)) θ := by
    intro θ
    exact ((hv _ (hmem θ)).1.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt θ
      (differentiable_circleMap 0 s θ).hasDerivAt
  have hint' : IntervalIntegrable (fun θ => fderiv ℝ v (circleMap 0 s θ) (deriv (circleMap 0 s) θ))
      MeasureTheory.volume 0 (2 * π) := by
    have : IntervalIntegrable (fun θ => reCLM (deriv (circleMap 0 s) θ •
        ((fderiv ℝ v (circleMap 0 s θ) 1 : ℂ) - I * (fderiv ℝ v (circleMap 0 s θ) I))))
        MeasureTheory.volume 0 (2 * π) := ⟨reCLM.integrable_comp hint.1, reCLM.integrable_comp hint.2⟩
    simpa only [reCLM_apply, hre] using this
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ) hint'
  have hper : circleMap 0 s (2 * π) = circleMap 0 s 0 := by
    simpa using periodic_circleMap 0 s 0
  rw [hper, sub_self] at hFTC
  rw [circleIntegral, ← reCLM_apply, ← reCLM.intervalIntegral_comp_comm hint]
  simpa only [reCLM_apply, hre] using hFTC

/-- **Local lemma.** A harmonic function on a collar of the unit circle with logarithmic growth, which tends to zero
at every point of the circle off a finite set, tends to zero at EVERY point of the circle. -/
theorem collar_tendsto_zero {r C : ℝ} (hr : r < 1) {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (ball 0 1 \ closedBall 0 r))
    (hgrowth : ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, |v w| ≤ C * (1 + Real.log (1 / (1 - ‖w‖))))
    {Q : Set ℂ} (hQ : Q.Finite)
    (hbd : ∀ q ∈ sphere (0 : ℂ) 1, q ∉ Q → Tendsto v (𝓝[ball 0 1] q) (𝓝 0)) :
    ∀ q ∈ sphere (0 : ℂ) 1, Tendsto v (𝓝[ball 0 1] q) (𝓝 0) := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = max r 0 := ⟨_, rfl⟩
  have hr₀1 : r₀ < 1 := by rw [hr₀]; exact max_lt hr one_pos
  have hr₀0 : 0 ≤ r₀ := by rw [hr₀]; exact le_max_right _ _
  have hrr₀ : r ≤ r₀ := by rw [hr₀]; exact le_max_left _ _
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (2 * r₀ + 1) / 3 := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (r₀ + 2) / 3 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (ρ + R) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hr₀ρ : r₀ < ρ := by rw [hρdef]; linarith
  have hρR : ρ < R := by rw [hρdef, hRdef]; linarith
  have hR1 : R < 1 := by rw [hRdef]; linarith
  have hρm : ρ < m := by rw [hmdef]; linarith
  have hmR : m < R := by rw [hmdef]; linarith
  have hm0 : 0 < m := hρ0.trans hρm
  have hR0 : 0 < R := hρ0.trans hρR
  have hρ1 : ρ < 1 := hρR.trans hR1
  set A : Set ℂ := ball 0 1 \ closedBall 0 r with hAdef
  have hAo : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hA : ∀ z : ℂ, r₀ < ‖z‖ → ‖z‖ < 1 → z ∈ A := fun z h1 h2 =>
    ⟨mem_ball_zero_iff.2 h2, fun h => (not_le.2 (hrr₀.trans_lt h1)) (mem_closedBall_zero_iff.1 h)⟩
  set f : ℂ → ℂ := fun z => (fderiv ℝ v z 1 : ℂ) - I * (fderiv ℝ v z I) with hfdef
  have hfd : ∀ z ∈ A, DifferentiableAt ℂ f z := fun z hz => HarmonicAt.differentiableAt_complex_partial (hv z hz)
  have hsph : ∀ s, r₀ < s → s < 1 → sphere (0 : ℂ) s ⊆ A := by
    intro s h1 h2 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact hA z (hz ▸ h1) (hz ▸ h2)
  have hfc : ∀ s, r₀ < s → s < 1 → ContinuousOn f (sphere 0 s) := fun s h1 h2 z hz =>
    (hfd z (hsph s h1 h2 hz)).continuousAt.continuousWithinAt
  have hr₀R : r₀ < R := hr₀ρ.trans hρR
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (∮ z in C(0, ρ), f z).im / (2 * π) := ⟨_, rfl⟩
  have hfρ : (∮ z in C(0, ρ), f z) = 2 * π * I * c := by
    have h0 : (∮ z in C(0, ρ), f z).re = 0 :=
      r1d_re_flux hρ0.le (fun z hz => hv z (hsph ρ hr₀ρ hρ1 hz))
        ((hfc ρ hr₀ρ hρ1).circleIntegrable hρ0.le)
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have h1 : c * (2 * π) = (∮ z in C(0, ρ), f z).im := by rw [hcdef]; exact div_mul_cancel₀ _ hpi
    apply Complex.ext
    · rw [h0]; simp
    · rw [← h1]; simp [mul_comm]
  have hfR : (∮ z in C(0, R), f z) = 2 * π * I * c := by
    rw [← hfρ]
    refine circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0) hρ0 hρR.le
      (s := ∅) countable_empty (fun z hz => ?_) fun z hz => ?_
    · rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact (hfd z (hA z (hr₀ρ.trans_le hz.2) (hz.1.trans_lt hR1))).continuousAt.continuousWithinAt
    · have hz' := hz.1
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hz'
      exact hfd z (hA z (hr₀ρ.trans hz'.2) (hz'.1.trans hR1))
  set h : ℂ → ℂ := fun z => f z - c * z⁻¹ with hhdef
  have hhd : ∀ z : ℂ, r₀ < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ h z := by
    intro z h1 h2
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hr₀0.trans_lt h1)
    exact (hfd z (hA z h1 h2)).sub ((differentiableAt_inv hz0).const_mul _)
  have hhc : ∀ s, r₀ < s → s < 1 → ContinuousOn h (sphere 0 s) := by
    intro s h1 h2 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact (hhd z (hz ▸ h1) (hz ▸ h2)).continuousAt.continuousWithinAt
  have hh0 : ∀ s, r₀ < s → s < 1 → (∮ z in C(0, s), f z) = 2 * π * I * c → (∮ z in C(0, s), h z) = 0 := by
    intro s h1 h2 h3
    have hs0 : 0 < s := hr₀0.trans_lt h1
    have hci : CircleIntegrable (fun z : ℂ => (c : ℂ) * z⁻¹) 0 s := by
      refine ContinuousOn.circleIntegrable hs0.le (continuousOn_const.mul (continuousOn_id.inv₀ ?_))
      intro z hz
      exact ne_of_mem_sphere hz hs0.ne'
    have h4 : (∮ z in C(0, s), z⁻¹) = 2 * π * I := by
      simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (mem_ball_self hs0)
    rw [hhdef, circleIntegral.integral_sub ((hfc s h1 h2).circleIntegrable hs0.le) hci,
      circleIntegral.integral_const_mul, h3, h4]
    ring
  have hhρ := hh0 ρ hr₀ρ hρ1 hfρ
  -- the two parts
  set k₀ : ℂ := (2 * π * I)⁻¹ with hk₀
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  set Φ : ℂ → ℂ := fun w => -(k₀ * ∮ z in C(0, R), h z * log (1 - z⁻¹ * w)) with hΦdef
  set Ψ : ℂ → ℂ := fun ζ => k₀ * ∮ z in C(0, ρ), h z * log (1 - z * ζ) with hΨdef
  have hinvR : ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 R) :=
    continuousOn_id.inv₀ fun z hz => ne_of_mem_sphere hz hR0.ne'
  have hΦ : ∀ w : ℂ, ‖w‖ < R → HasDerivAt Φ (k₀ * ∮ z in C(0, R), h z / (z - w)) w := by
    intro w hw
    have h1 := r1d_hasDerivAt_logInt (s := R) (A := R⁻¹) (h := h) (a := fun z => z⁻¹) hR0.le
      (inv_nonneg.2 hR0.le) (hhc R hr₀R hR1) hinvR
      (fun z hz => by rw [norm_inv, mem_sphere_zero_iff_norm.1 hz]) (ζ := w)
      (by rw [inv_mul_lt_iff₀ hR0, mul_one]; exact hw)
    have h2 : (∮ z in C(0, R), h z * (-(z⁻¹) / (1 - z⁻¹ * w))) = -∮ z in C(0, R), h z / (z - w) := by
      have : (∮ z in C(0, R), h z * (-(z⁻¹) / (1 - z⁻¹ * w)))
          = ∮ z in C(0, R), (-1 : ℂ) * (h z / (z - w)) := by
        refine circleIntegral.integral_congr hR0.le fun z hz => ?_
        have hz0 : z ≠ 0 := ne_of_mem_sphere hz hR0.ne'
        have hzw : z - w ≠ 0 := by
          intro he
          rw [sub_eq_zero] at he
          rw [← he, mem_sphere_zero_iff_norm.1 hz] at hw
          exact lt_irrefl _ hw
        have e : 1 - z⁻¹ * w = z⁻¹ * (z - w) := by rw [mul_sub, inv_mul_cancel₀ hz0]
        show h z * (-(z⁻¹) / (1 - z⁻¹ * w)) = -1 * (h z / (z - w))
        rw [e, neg_div, div_mul_cancel_left₀ (inv_ne_zero hz0)]
        ring
      rw [this, circleIntegral.integral_const_mul, neg_one_mul]
    have h3 := (h1.const_mul k₀).neg
    rw [h2, mul_neg, neg_neg] at h3
    exact h3
  have hΨ : ∀ ζ : ℂ, ρ * ‖ζ‖ < 1 → HasDerivAt Ψ (k₀ * ∮ z in C(0, ρ), h z * (-z / (1 - z * ζ))) ζ := by
    intro ζ hζ
    exact (r1d_hasDerivAt_logInt (s := ρ) (A := ρ) (h := h) (a := fun z => z) hρ0.le hρ0.le
      (hhc ρ hr₀ρ hρ1) continuousOn_id (fun z hz => (mem_sphere_zero_iff_norm.1 hz).le) hζ).const_mul k₀
  have hinvρ : ∀ w : ℂ, ρ < ‖w‖ → ρ * ‖w⁻¹‖ < 1 := by
    intro w hw
    rw [norm_inv, ← div_eq_mul_inv, div_lt_one (hρ0.trans hw)]
    exact hw
  have hFin : ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < 1 →
      HasDerivAt (fun w => Ψ w⁻¹) (-(k₀ * ∮ z in C(0, ρ), h z / (z - w))) w := by
    intro w hw _
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hρ0.trans hw)
    have h1 := (hΨ w⁻¹ (hinvρ w hw)).comp w (hasDerivAt_inv hw0)
    have hzw : ∀ z ∈ sphere (0 : ℂ) ρ, z - w ≠ 0 := by
      intro z hz he
      rw [sub_eq_zero] at he
      rw [← he, mem_sphere_zero_iff_norm.1 hz] at hw
      exact lt_irrefl _ hw
    have h2 : (∮ z in C(0, ρ), h z * (-z / (1 - z * w⁻¹))) * -(w ^ 2)⁻¹
        = -∮ z in C(0, ρ), h z / (z - w) := by
      have hci1 : CircleIntegrable (fun z => h z / (z - w)) 0 ρ :=
        ContinuousOn.circleIntegrable hρ0.le
          ((hhc ρ hr₀ρ hρ1).div (continuousOn_id.sub continuousOn_const) hzw)
      have hci2 : CircleIntegrable (fun z => w⁻¹ * h z) 0 ρ :=
        ContinuousOn.circleIntegrable hρ0.le (continuousOn_const.mul (hhc ρ hr₀ρ hρ1))
      have : (∮ z in C(0, ρ), (-(w ^ 2)⁻¹) * (h z * (-z / (1 - z * w⁻¹))))
          = ∮ z in C(0, ρ), ((-1 : ℂ) * (h z / (z - w)) - w⁻¹ * h z) := by
        refine circleIntegral.integral_congr hρ0.le fun z hz => ?_
        have h3 := hzw z hz
        have h4 : w - z ≠ 0 := fun he => h3 (by linear_combination -he)
        have e : 1 - z * w⁻¹ = (w - z) / w := by field_simp
        show -(w ^ 2)⁻¹ * (h z * (-z / (1 - z * w⁻¹))) = -1 * (h z / (z - w)) - w⁻¹ * h z
        rw [e]
        field_simp
        ring
      have hci3 : CircleIntegrable (fun z => (-1 : ℂ) * (h z / (z - w))) 0 ρ :=
        ContinuousOn.circleIntegrable hρ0.le (continuousOn_const.mul
          ((hhc ρ hr₀ρ hρ1).div (continuousOn_id.sub continuousOn_const) hzw))
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub hci3 hci2,
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul, hhρ, mul_zero, sub_zero,
        neg_one_mul] at this
      rw [mul_comm]
      exact this
    rw [mul_assoc, h2, mul_neg] at h1
    exact h1
  have hsum : ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < R →
      k₀ * (∮ z in C(0, R), h z / (z - w)) + -(k₀ * ∮ z in C(0, ρ), h z / (z - w)) = h w := by
    intro w h1 h2
    rw [← sub_eq_add_neg, ← mul_sub, r1d_cauchy_annulus hρ0 h1 h2
      (fun z h3 h4 => hhd z (hr₀ρ.trans_le h3) (h4.trans_lt hR1))]
    exact inv_mul_cancel_left₀ h2πI _
  -- the difference is constant on the annulus
  set D : ℂ → ℝ := fun z => v z - c * Real.log ‖z‖ - (Φ z).re - (Ψ z⁻¹).re with hDdef
  set S : Set ℂ := {z : ℂ | ‖z‖ ∈ Ioo ρ R} with hSdef
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_norm
  have hSc : IsPreconnected S :=
    r1d_isPreconnected_norm isPreconnected_Ioo fun x hx => hρ0.trans hx.1
  have hD : ∀ z ∈ S, HasFDerivAt D (0 : ℂ →L[ℝ] ℝ) z := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hρ0.trans hz.1)
    have hz1 : ‖z‖ < 1 := hz.2.trans hR1
    have hzA : z ∈ A := hA z (hr₀ρ.trans hz.1) hz1
    have hre : ∀ (G : ℂ → ℂ) (d : ℂ), HasDerivAt G d z →
        HasFDerivAt (fun x => (G x).re) (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)) z :=
      fun G d hG => reCLM.hasFDerivAt.comp z (hG.hasFDerivAt.restrictScalars ℝ)
    have hlog : HasFDerivAt (fun x : ℂ => Real.log ‖x‖)
        (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)) z := by
      have h1 : HasDerivAt (fun x => log (x / z)) z⁻¹ z := by
        have h2 : HasDerivAt (fun x : ℂ => x / z) z⁻¹ z := by
          simpa [one_div] using (hasDerivAt_id z).div_const z
        have h3 := h2.clog (by rw [div_self hz0]; exact one_mem_slitPlane)
        rwa [div_self hz0, div_one] at h3
      refine ((hre _ _ h1).add_const (Real.log ‖z‖)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with x hx
      rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hz0)]
      ring
    have hvd : HasFDerivAt v (fderiv ℝ v z) z := ((hv z hzA).1.differentiableAt two_ne_zero).hasFDerivAt
    have h1 := ((hvd.sub (hlog.const_mul c)).sub (hre _ _ (hΦ z hz.2))).sub (hre _ _ (hFin z hz.1 hz1))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
    have hfξ : fderiv ℝ v z ξ = (ξ * f z).re := by
      have : ξ = ξ.re • (1 : ℂ) + ξ.im • I := by apply Complex.ext <;> simp
      conv_lhs => rw [this, map_add, map_smul, map_smul]
      simp [hfdef, mul_re, mul_im]
    have hfz : f z = c * z⁻¹ + (k₀ * (∮ y in C(0, R), h y / (y - z))
        + -(k₀ * ∮ y in C(0, ρ), h y / (y - z))) := by
      rw [hsum z hz.1 hz.2, hhdef]; ring
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, reCLM_apply,
      smul_eq_mul, zero_apply]
    rw [hfξ, hfz]
    simp only [mul_add, add_re, mul_left_comm ξ (c : ℂ), re_ofReal_mul]
    ring
  have hmS : (m : ℂ) ∈ S := by
    show ‖(m : ℂ)‖ ∈ Ioo ρ R
    rw [norm_real, Real.norm_of_nonneg hm0.le]; exact ⟨hρm, hmR⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = D m := ⟨_, rfl⟩
  have hDk : ∀ z ∈ S, D z = k := by
    intro z hz
    rw [hkdef]
    exact hSo.is_const_of_fderiv_eq_zero hSc (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hD x hx).fderiv) hz hmS
  -- glue
  set P₁ : ℂ → ℝ := fun z => k + (Φ z).re + (Ψ ((starRingEnd ℂ) z)).re with hP₁
  set P₂ : ℂ → ℝ := fun z => v z - c * Real.log ‖z‖ - (Ψ z⁻¹).re + (Ψ ((starRingEnd ℂ) z)).re with hP₂
  have h12 : ∀ z ∈ S, P₁ z = P₂ z := by
    intro z hz
    have := hDk z hz
    simp only [hDdef] at this
    simp only [hP₁, hP₂]
    linarith
  set H : ℂ → ℝ := fun z => if ‖z‖ < m then P₁ z else P₂ z with hHdef
  have hH1 : ∀ z : ℂ, ‖z‖ < R → H =ᶠ[𝓝 z] P₁ := by
    intro z hz
    rcases lt_or_ge ‖z‖ m with h1 | h1
    · filter_upwards [(isOpen_Iio.preimage continuous_norm).mem_nhds (show ‖z‖ ∈ Iio m from h1)] with x hx
      exact if_pos hx
    · have hzS : z ∈ S := ⟨hρm.trans_le h1, hz⟩
      filter_upwards [hSo.mem_nhds hzS] with x hx
      simp only [hHdef]
      split_ifs
      · rfl
      · exact (h12 x hx).symm
  have hH2 : ∀ z : ℂ, ρ < ‖z‖ → H =ᶠ[𝓝 z] P₂ := by
    intro z hz
    rcases lt_or_ge ‖z‖ m with h1 | h1
    · have hzS : z ∈ S := ⟨hz, h1.trans hmR⟩
      filter_upwards [hSo.mem_nhds hzS,
        (isOpen_Iio.preimage continuous_norm).mem_nhds (show ‖z‖ ∈ Iio m from h1)] with x hx hx'
      simp only [hHdef]
      rw [if_pos (show ‖x‖ < m from hx')]
      exact h12 x hx
    · rcases lt_or_ge ‖z‖ R with h2 | h2
      · filter_upwards [hH1 z h2, hSo.mem_nhds (show z ∈ S from ⟨hz, h2⟩)] with x hx hx'
        rw [hx]; exact h12 x hx'
      · filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds
          (show ‖z‖ ∈ Ioi m from hmR.trans_le h2)] with x hx
        exact if_neg (not_lt.2 (le_of_lt hx))
  -- the reflected part
  have hQ' : ∀ z : ℂ, ‖z‖ < 1 → HarmonicAt (fun z => (Ψ ((starRingEnd ℂ) z)).re) z := by
    intro z hz
    set G : ℂ → ℂ := (starRingEnd ℂ) ∘ Ψ ∘ (starRingEnd ℂ) with hG
    have hGd : DifferentiableOn ℂ G (ball 0 1) := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      have h1 : DifferentiableAt ℂ Ψ ((starRingEnd ℂ) x) := by
        refine (hΨ _ ?_).differentiableAt
        rw [RCLike.norm_conj]
        nlinarith [norm_nonneg x]
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      exact h2.differentiableWithinAt
    have h3 := (hGd.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))).harmonicAt_re
    have e : (fun z => (G z).re) = fun z => (Ψ ((starRingEnd ℂ) z)).re := by
      funext x; simp [hG, Complex.conj_re]
    rwa [e] at h3
  have hHharm : HarmonicOnNhd H (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rcases lt_or_ge ‖z‖ m with h1 | h1
    · have h2 : ‖z‖ < R := h1.trans hmR
      refine (harmonicAt_congr_nhds (hH1 z h2)).2 ?_
      have hΦa : AnalyticAt ℂ Φ z := by
        have : DifferentiableOn ℂ Φ (ball 0 R) := fun x hx =>
          (hΦ x (mem_ball_zero_iff.1 hx)).differentiableAt.differentiableWithinAt
        exact this.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))
      exact ((harmonicAt_const k).add hΦa.harmonicAt_re).add (hQ' z hz)
    · have h2 : ρ < ‖z‖ := hρm.trans_le h1
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hρ0.trans h2)
      refine (harmonicAt_congr_nhds (hH2 z h2)).2 ?_
      have hFa : AnalyticAt ℂ (fun w => Ψ w⁻¹) z := by
        have : DifferentiableOn ℂ (fun w => Ψ w⁻¹) {w : ℂ | ‖w‖ ∈ Ioo ρ 1} := fun x hx =>
          (hFin x hx.1 hx.2).differentiableAt.differentiableWithinAt
        exact this.analyticAt ((isOpen_Ioo.preimage continuous_norm).mem_nhds ⟨h2, hz⟩)
      have hl : HarmonicAt (fun x : ℂ => Real.log ‖x‖) z := analyticAt_id.harmonicAt_log_norm hz0
      have hvz : HarmonicAt v z := hv z (hA z (hr₀ρ.trans h2) hz)
      exact ((hvz.sub (hl.const_smul (c := c))).sub hFa.harmonicAt_re).add (hQ' z hz)
  -- growth
  have hΨc : ∀ t : ℝ, ρ * t < 1 → ContinuousOn (fun ζ => (Ψ ζ).re) (closedBall 0 t) := by
    intro t ht x hx
    rw [mem_closedBall_zero_iff] at hx
    refine (continuous_re.continuousAt.comp (hΨ x ?_).differentiableAt.continuousAt).continuousWithinAt
    exact (mul_le_mul_of_nonneg_left hx hρ0.le).trans_lt ht
  have hΨm : ρ * m⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hm0]; exact hρm
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) m⁻¹).exists_bound_of_continuousOn (hΨc _ hΨm)
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hΨc 1 (by rw [mul_one]; exact hρ1))
  have hQb : ∀ z : ℂ, ‖z‖ ≤ 1 → |(Ψ ((starRingEnd ℂ) z)).re| ≤ M₃ := by
    intro z hz
    refine (Real.norm_eq_abs _).symm.le.trans (hM₃ _ ?_)
    rw [mem_closedBall_zero_iff, RCLike.norm_conj]; exact hz
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, ∀ z ∈ closedBall (0 : ℂ) m, ‖P₁ z‖ ≤ M₁ := by
    refine (isCompact_closedBall (0 : ℂ) m).exists_bound_of_continuousOn fun x hx => ?_
    rw [mem_closedBall_zero_iff] at hx
    have h1 : ContinuousAt (fun z => (Φ z).re) x :=
      continuous_re.continuousAt.comp (hΦ x (hx.trans_lt hmR)).differentiableAt.continuousAt
    have h2 : ContinuousAt (fun z => (Ψ ((starRingEnd ℂ) z)).re) x :=
      (hQ' x (hx.trans_lt (hmR.trans hR1))).1.continuousAt
    exact ((continuousAt_const.add h1).add h2).continuousWithinAt
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |M₁| + |C| + |c * Real.log m| + |M₂| + |M₃| := ⟨_, rfl⟩
  have hgr : ∀ z ∈ ball (0 : ℂ) 1, 0 < ‖z‖ → |H z| ≤ (K + |C|) * (1 + Real.log (1 / (1 - ‖z‖))) := by
    intro z hz _
    have hz' := mem_ball_zero_iff.1 hz
    have hL : 0 ≤ Real.log (1 / (1 - ‖z‖)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith [norm_nonneg z])
    have hK0 : 0 ≤ K := by rw [hKdef]; positivity
    have hfin : K + |C| * Real.log (1 / (1 - ‖z‖)) ≤ (K + |C|) * (1 + Real.log (1 / (1 - ‖z‖))) := by
      nlinarith [abs_nonneg C, mul_nonneg hK0 hL]
    refine le_trans ?_ hfin
    have hCL : 0 ≤ |C| * Real.log (1 / (1 - ‖z‖)) := mul_nonneg (abs_nonneg _) hL
    simp only [hHdef]
    split_ifs with h1
    · have := hM₁ z (mem_closedBall_zero_iff.2 h1.le)
      rw [Real.norm_eq_abs] at this
      have := le_abs_self M₁
      have : |M₁| ≤ K := by
        rw [hKdef]
        linarith [abs_nonneg C, abs_nonneg (c * Real.log m), abs_nonneg M₂, abs_nonneg M₃]
      linarith
    · rw [not_lt] at h1
      have h2 : ρ < ‖z‖ := hρm.trans_le h1
      have hv1 : |v z| ≤ |C| * (1 + Real.log (1 / (1 - ‖z‖))) :=
        (hgrowth z (hA z (hr₀ρ.trans h2) hz')).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      have hl : |c * Real.log ‖z‖| ≤ |c * Real.log m| := by
        have h3 : Real.log m ≤ Real.log ‖z‖ := Real.log_le_log hm0 h1
        have h4 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) hz'.le
        rw [abs_mul, abs_mul, abs_of_nonpos h4, abs_of_nonpos (h3.trans h4)]
        exact mul_le_mul_of_nonneg_left (neg_le_neg h3) (abs_nonneg _)
      have h5 : |(Ψ z⁻¹).re| ≤ |M₂| := by
        refine ((Real.norm_eq_abs _).symm.le.trans (hM₂ _ ?_)).trans (le_abs_self _)
        rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_anti₀ hm0 h1
      have h6 := (hQb z hz'.le).trans (le_abs_self M₃)
      have h7 : |P₂ z| ≤ |v z| + |c * Real.log ‖z‖| + |(Ψ z⁻¹).re| + |(Ψ ((starRingEnd ℂ) z)).re| := by
        simp only [hP₂]
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      have : |C| + |c * Real.log m| + |M₂| + |M₃| ≤ K := by
        rw [hKdef]; linarith [abs_nonneg M₁]
      linarith
  -- boundary values
  have hsphc : ∀ q ∈ sphere (0 : ℂ) 1, Tendsto (fun z => c * Real.log ‖z‖ + (Ψ z⁻¹).re
      - (Ψ ((starRingEnd ℂ) z)).re) (𝓝 q) (𝓝 0) := by
    intro q hq
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    have hq0 : q ≠ 0 := norm_pos_iff.1 (hq1 ▸ one_pos)
    have hcq : (starRingEnd ℂ) q = q⁻¹ := (inv_eq_conj hq1).symm
    have hΨq : ContinuousAt Ψ q⁻¹ := by
      refine (hΨ _ ?_).differentiableAt.continuousAt
      rw [norm_inv, hq1, inv_one, mul_one]; exact hρ1
    have h1 : ContinuousAt (fun z => c * Real.log ‖z‖) q :=
      continuousAt_const.mul (continuous_norm.continuousAt.log (by rw [hq1]; exact one_ne_zero))
    have h2 : ContinuousAt (fun z => (Ψ z⁻¹).re) q :=
      continuous_re.continuousAt.comp (hΨq.comp (continuousAt_inv₀ hq0))
    have h3 : ContinuousAt (fun z => (Ψ ((starRingEnd ℂ) z)).re) q :=
      continuous_re.continuousAt.comp (ContinuousAt.comp (g := Ψ) (by rw [hcq]; exact hΨq)
        continuous_conj.continuousAt)
    have h4 := (h1.add h2).sub h3
    have e : c * Real.log ‖q‖ + (Ψ q⁻¹).re - (Ψ ((starRingEnd ℂ) q)).re = 0 := by
      rw [hq1, hcq, Real.log_one]; ring
    rw [← e]
    exact h4
  have hnear : ∀ q ∈ sphere (0 : ℂ) 1, ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] q, m < ‖z‖ := by
    intro q hq
    refine nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_norm).mem_nhds ?_)
    show m < ‖q‖
    rw [mem_sphere_zero_iff_norm.1 hq]; exact hmR.trans hR1
  have hH0 : ∀ z ∈ ball (0 : ℂ) 1, H z = 0 := by
    refine InteractingSLE.WangWu.eqOn_zero_of_log_growth hHharm hQ hgr fun q hq hqQ => ?_
    have h1 : Tendsto (fun z => v z - (c * Real.log ‖z‖ + (Ψ z⁻¹).re - (Ψ ((starRingEnd ℂ) z)).re))
        (𝓝[ball 0 1] q) (𝓝 0) := by
      simpa using (hbd q hq hqQ).sub ((hsphc q hq).mono_left nhdsWithin_le_nhds)
    refine h1.congr' ?_
    filter_upwards [hnear q hq] with z hz
    simp only [hHdef, hP₂]
    rw [if_neg (not_lt.2 hz.le)]
    ring
  intro q hq
  refine ((hsphc q hq).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hnear q hq, self_mem_nhdsWithin] with z hz hzb
  have h1 := hH0 z hzb
  simp only [hHdef, hP₂] at h1
  rw [if_neg (not_lt.2 hz.le)] at h1
  linarith

/-- **Maximum principle.** A harmonic function on an open subset of the plane which is small off compact subsets
is zero. No connectedness and no boundedness. -/
theorem eqOn_zero_of_small_off_compact {V : Set ℂ} (hV : IsOpen V) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u V)
    (h : ∀ ε > (0 : ℝ), ∃ K ⊆ V, IsCompact K ∧ ∀ w ∈ V \ K, |u w| < ε) : EqOn u 0 V := by
  have key : ∀ u : ℂ → ℝ, HarmonicOnNhd u V →
      (∀ ε > (0 : ℝ), ∃ K ⊆ V, IsCompact K ∧ ∀ w ∈ V \ K, |u w| < ε) → ∀ w₀ ∈ V, u w₀ ≤ 0 := by
    intro u hu h w₀ hw₀
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨K, hKV, hK, hsmall⟩ := h (u w₀) hpos
    have hw₀K : w₀ ∈ K := by
      by_contra hn
      exact absurd (hsmall w₀ ⟨hw₀, hn⟩) (not_lt.2 (le_abs_self _))
    have huc : ContinuousOn u K := fun x hx => (hu x (hKV hx)).1.continuousAt.continuousWithinAt
    obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn ⟨w₀, hw₀K⟩ huc
    have hMw : u w₀ ≤ u x := hx hw₀K
    have hle : ∀ z ∈ V, u z ≤ u x := by
      intro z hz
      by_cases hzK : z ∈ K
      · exact hx hzK
      · exact ((le_abs_self _).trans (hsmall z ⟨hz, hzK⟩).le).trans hMw
    set S : Set ℂ := K ∩ u ⁻¹' {u x} with hS
    have hSc : IsClosed S := huc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    have hSo : IsOpen S := by
      rw [Metric.isOpen_iff]
      rintro y ⟨hyK, hyx⟩
      obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV y (hKV hyK)
      have huB : HarmonicOnNhd u (ball y δ) := fun z hz => hu z (hδV hz)
      obtain ⟨F, hF, hFu⟩ := huB.exists_analyticOnNhd_ball_re_eq
      have hyx' : u y = u x := hyx
      have hmax : IsMaxOn (norm ∘ fun z => Complex.exp (F z)) (ball y δ) y := by
        intro z hz
        have h1 : (F z).re = u z := hFu hz
        have h2 : (F y).re = u y := hFu (mem_ball_self hδ)
        show ‖Complex.exp (F z)‖ ≤ ‖Complex.exp (F y)‖
        rw [Complex.norm_exp, Complex.norm_exp, h1, h2, hyx']
        exact Real.exp_le_exp.2 (hle z (hδV hz))
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball y δ).isPreconnected
        isOpen_ball (fun z hz => (hF z hz).differentiableAt.cexp.differentiableWithinAt) (mem_ball_self hδ) hmax
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have h1 : (F z).re = u z := hFu hz
      have h2 : (F y).re = u y := hFu (mem_ball_self hδ)
      have h3 : u z = u x := by
        have := congrArg norm (hconst hz)
        rw [Function.const_apply, Complex.norm_exp, Complex.norm_exp, h1, h2, hyx'] at this
        exact Real.exp_injective this
      refine ⟨?_, h3⟩
      by_contra hn
      have := hsmall z ⟨hδV hz, hn⟩
      rw [h3] at this
      exact absurd (hMw.trans (le_abs_self _)) (not_le.2 this)
    have hSuniv : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨x, hxK, rfl⟩
    exact noncompact_univ ℂ (hSuniv ▸ hK.of_isClosed_subset hSc inter_subset_left)
  intro w hw
  have h1 := key u hu h w hw
  have h2 := key (-u) hu.neg (fun ε hε => by simpa using h ε hε) w hw
  simp only [Pi.neg_apply] at h2
  show u w = 0
  linarith

/-- **The two together**: finitely many collar charts which cover `V` near its boundary. -/
theorem eqOn_zero_of_collar_charts {V : Set ℂ} (hV : IsOpen V) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u V) {ι : Type} [Finite ι] (φ : ι → ℂ → ℂ) {r : ℝ} (hr : r < 1)
    (hφd : ∀ i, DifferentiableOn ℂ (φ i) (ball 0 1 \ closedBall 0 r))
    (hφV : ∀ i, MapsTo (φ i) (ball 0 1 \ closedBall 0 r) V)
    (hcpt : ∀ ρ, r ≤ ρ → ρ < 1 → ∃ K ⊆ V, IsCompact K ∧ V \ K ⊆ ⋃ i, φ i '' (ball 0 1 \ closedBall 0 ρ))
    (hgrowth : ∀ i, ∃ C : ℝ, ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r,
      |u (φ i w)| ≤ C * (1 + Real.log (1 / (1 - ‖w‖))))
    (hbd : ∀ i, ∃ Q : Set ℂ, Q.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ Q →
      Tendsto (fun w => u (φ i w)) (𝓝[ball 0 1] q) (𝓝 0)) :
    EqOn u 0 V := by
  refine eqOn_zero_of_small_off_compact hV hu fun ε hε => ?_
  have hA : IsOpen (ball (0 : ℂ) 1 \ closedBall 0 r) := isOpen_ball.sdiff isClosed_closedBall
  have hρi : ∀ i, ∃ ρ : ℝ, ρ < 1 ∧ ∀ w ∈ ball (0 : ℂ) 1, ρ < ‖w‖ → |u (φ i w)| < ε := by
    intro i
    obtain ⟨C, hC⟩ := hgrowth i
    obtain ⟨Q, hQ, hQb⟩ := hbd i
    have hvh : HarmonicOnNhd (fun w => u (φ i w)) (ball 0 1 \ closedBall 0 r) :=
      LQGMetric.harmonicOnNhd_comp_holo hV hA hu (hφd i) (hφV i)
    have hall := collar_tendsto_zero hr hvh hC hQ hQb
    set U : Set ℂ := interior {w | w ∈ ball (0 : ℂ) 1 → |u (φ i w)| < ε} with hU
    have hsph : sphere (0 : ℂ) 1 ⊆ U := by
      intro q hq
      rw [hU, mem_interior_iff_mem_nhds]
      have := Metric.tendsto_nhds.1 (hall q hq) ε hε
      simp only [Real.dist_eq, sub_zero] at this
      exact eventually_nhdsWithin_iff.1 this
    have hcpt' : IsCompact (closedBall (0 : ℂ) 1 \ U) := (isCompact_closedBall _ _).diff isOpen_interior
    have hmem : ∀ w ∈ ball (0 : ℂ) 1, ε ≤ |u (φ i w)| → w ∈ closedBall (0 : ℂ) 1 \ U := by
      intro w hw h1
      refine ⟨ball_subset_closedBall hw, fun h2 => ?_⟩
      exact absurd (interior_subset h2 hw) (not_lt.2 h1)
    rcases (closedBall (0 : ℂ) 1 \ U).eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, one_pos, fun w hw _ => ?_⟩
      by_contra h1
      have := hmem w hw (not_lt.1 h1)
      rw [h0] at this
      exact this
    · obtain ⟨x, hx, hmax⟩ := hcpt'.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨‖x‖, ?_, fun w hw h1 => ?_⟩
      · refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx.1) fun he => ?_
        exact hx.2 (hsph (mem_sphere_zero_iff_norm.2 he))
      · by_contra h2
        exact absurd (hmax (hmem w hw (not_lt.1 h2))) (not_le.2 h1)
  choose ρf hρf1 hρf using hρi
  obtain ⟨ρ, hρr, hρ1, hρle⟩ : ∃ ρ, r ≤ ρ ∧ ρ < 1 ∧ ∀ i, ρf i ≤ ρ := by
    have hfin : (insert r (range ρf)).Finite := (finite_range ρf).insert r
    obtain ⟨ρ, hρ, hmax⟩ := Set.exists_max_image (insert r (range ρf)) id hfin (insert_nonempty _ _)
    refine ⟨ρ, hmax r (mem_insert _ _), ?_, fun i => hmax _ (mem_insert_of_mem _ (mem_range_self i))⟩
    rcases hρ with rfl | ⟨i, rfl⟩
    exacts [hr, hρf1 i]
  obtain ⟨K, hKV, hK, hsub⟩ := hcpt ρ hρr hρ1
  refine ⟨K, hKV, hK, fun w hw => ?_⟩
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (hsub hw)
  refine hρf i z hz.1 ((hρle i).trans_lt ?_)
  exact not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)

/-- A component of the complement of a closed connected set: its complement is preconnected. -/
private lemma r1d_isPreconnected_compl {K : Set ℂ} (hK : IsClosed K) (hKc : IsPreconnected K) (hne : K.Nonempty)
    {z₀ : ℂ} (hz₀ : z₀ ∉ K) : IsPreconnected (connectedComponentIn Kᶜ z₀)ᶜ := by
  set W := connectedComponentIn Kᶜ z₀ with hW
  have hWK : K ⊆ Wᶜ := fun x hx hxW => connectedComponentIn_subset _ _ hxW hx
  obtain ⟨k, hk⟩ := hne
  refine isPreconnected_of_forall k fun y hy => ?_
  by_cases hyK : y ∈ K
  · exact ⟨K, hWK, hk, hyK, hKc⟩
  set U := connectedComponentIn Kᶜ y with hU
  have hyU : y ∈ U := mem_connectedComponentIn hyK
  have hUK : U ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hUW : U ⊆ Wᶜ := by
    intro x hxU hxW
    have h1 : connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ z₀ :=
      (connectedComponentIn_eq hxU).trans (connectedComponentIn_eq hxW).symm
    exact hy (by rw [hW, ← h1]; exact hyU)
  have hcl : closure U ⊆ U ∪ K := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inr hxK
    have hxo : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
    obtain ⟨w, hwx, hwU⟩ := mem_closure_iff.1 hx _ hxo (mem_connectedComponentIn hxK)
    have h1 : connectedComponentIn Kᶜ x = U :=
      (connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwU).symm
    exact Or.inl (h1 ▸ mem_connectedComponentIn hxK)
  have hfr : (frontier U).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨y, hyU⟩, fun h => ?_⟩
    exact hUK (h ▸ mem_univ k) hk
  obtain ⟨x, hx⟩ := hfr
  have hxK : x ∈ K := by
    have hUo : IsOpen U := hK.isOpen_compl.connectedComponentIn
    rw [hUo.frontier_eq] at hx
    exact (hcl hx.1).resolve_left hx.2
  have hun : closure U ∪ K = U ∪ K :=
    Subset.antisymm (union_subset hcl subset_union_right) (union_subset_union_left _ subset_closure)
  have hpc : IsPreconnected (U ∪ K) := by
    rw [← hun]
    exact IsPreconnected.union x (frontier_subset_closure hx) hxK
      isPreconnected_connectedComponentIn.closure hKc
  exact ⟨U ∪ K, union_subset hUW hWK, Or.inr hk, Or.inl hyU, hpc⟩

/-- After the inversion at a point of a compact connected complement, no complementary component is bounded. -/
private lemma r1d_unbounded_inv {W W' : Set ℂ} (hWo : IsOpen W) (hWc : IsCompact Wᶜ) (hWp : IsPreconnected Wᶜ)
    {a : ℂ} (ha : a ∉ W) (hW' : ∀ ζ : ℂ, ζ ∈ W' ↔ ζ = 0 ∨ a + ζ⁻¹ ∈ W) {ζ : ℂ} (hζ : ζ ∉ W') :
    ¬ Bornology.IsBounded (connectedComponentIn W'ᶜ ζ) := by
  intro hb
  obtain ⟨B, hB0, hB⟩ := hb.exists_pos_norm_le
  have hζ0 : ζ ≠ 0 := fun h => hζ ((hW' ζ).2 (Or.inl h))
  obtain ⟨b, hbdef⟩ : ∃ b, b = a + ζ⁻¹ := ⟨_, rfl⟩
  have hbW : b ∉ W := fun h => hζ ((hW' ζ).2 (Or.inr (hbdef ▸ h)))
  have hba : 0 < dist b a := by
    rw [dist_pos, hbdef]; simpa using hζ0
  obtain ⟨δ, hδ0, hδB, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < B⁻¹ ∧ δ < dist b a := by
    refine ⟨min (B⁻¹ / 2) (dist b a / 2), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (half_lt_self (inv_pos.2 hB0))
    · exact (min_le_right _ _).trans_lt (half_lt_self hba)
  set T : Set ℂ := Wᶜ \ ball a δ with hTdef
  have hTc : IsCompact T := hWc.diff isOpen_ball
  have hbT : b ∈ T := ⟨hbW, fun h => absurd (mem_ball.1 h) (not_lt.2 hδb.le)⟩
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc
  set E := connectedComponentIn T b with hE
  have hET : E ⊆ T := connectedComponentIn_subset _ _
  have hEa : ∀ y ∈ E, y ≠ a := by
    intro y hy h
    exact (hET hy).2 (h ▸ mem_ball_self hδ0)
  have hEfar : ∀ y ∈ E, dist y a ≠ δ := by
    intro y hy hyd
    have hsub : (fun y => (y - a)⁻¹) '' E ⊆ connectedComponentIn W'ᶜ ζ := by
      refine (isPreconnected_connectedComponentIn.image _ ?_).subset_connectedComponentIn ?_ ?_
      · exact (continuousOn_id.sub continuousOn_const).inv₀ fun x hx => sub_ne_zero.2 (hEa x hx)
      · refine ⟨b, mem_connectedComponentIn hbT, ?_⟩
        show (b - a)⁻¹ = ζ
        rw [hbdef, add_sub_cancel_left, inv_inv]
      · rintro _ ⟨x, hx, rfl⟩ h
        rcases (hW' _).1 h with h0 | h0
        · exact inv_ne_zero (sub_ne_zero.2 (hEa x hx)) h0
        · rw [inv_inv, add_sub_cancel] at h0
          exact (hET hx).1 h0
    have h1 := hB _ (hsub ⟨y, hy, rfl⟩)
    rw [norm_inv, ← dist_eq_norm, hyd] at h1
    exact absurd ((inv_le_comm₀ hδ0 hB0).1 h1) (not_le.2 hδB)
  -- a clopen piece of `T` away from the circle
  set L : Set T := {y | dist (y : ℂ) a = δ} with hL
  have hLc : IsCompact L :=
    (isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const).isCompact
  have hEsub : E = Subtype.val '' connectedComponent (⟨b, hbT⟩ : T) := connectedComponentIn_eq_image hbT
  have hdisj : L ∩ ⋂ s : {s : Set T // IsClopen s ∧ (⟨b, hbT⟩ : T) ∈ s}, (s : Set T) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    exact hEfar y (hEsub ▸ ⟨y, hy.2, rfl⟩) hy.1
  obtain ⟨u, hu⟩ := hLc.elim_finite_subfamily_closed
    (fun s : {s : Set T // IsClopen s ∧ (⟨b, hbT⟩ : T) ∈ s} => (s : Set T)) (fun s => s.2.1.isClosed)
    (disjoint_iff_inter_eq_empty.2 hdisj)
  set Z : Set T := ⋂ s ∈ u, (s : Set T) with hZ
  have hZo : IsClopen Z := isClopen_biInter_finset fun s _ => s.2.1
  have hbZ : (⟨b, hbT⟩ : T) ∈ Z := mem_iInter₂.2 fun s _ => s.2.2
  have hZc : IsClosed (Subtype.val '' Z : Set ℂ) := (hZo.isClosed.isCompact.image continuous_subtype_val).isClosed
  set Z' : Set ℂ := Subtype.val '' Zᶜ ∪ (Wᶜ ∩ closedBall a δ) with hZ'
  have hZ'c : IsClosed Z' :=
    ((hZo.compl.isClosed.isCompact.image continuous_subtype_val).isClosed).union
      (hWo.isClosed_compl.inter isClosed_closedBall)
  have hcover : Wᶜ ⊆ Subtype.val '' Z ∪ Z' := by
    intro x hx
    by_cases hxa : x ∈ ball a δ
    · exact Or.inr (Or.inr ⟨hx, ball_subset_closedBall hxa⟩)
    have hxT : x ∈ T := ⟨hx, hxa⟩
    by_cases hxZ : (⟨x, hxT⟩ : T) ∈ Z
    · exact Or.inl ⟨_, hxZ, rfl⟩
    · exact Or.inr (Or.inl ⟨_, hxZ, rfl⟩)
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hWp _ _ hZc hZ'c hcover
    ⟨b, hbW, _, hbZ, rfl⟩ ⟨a, ha, Or.inr ⟨ha, mem_closedBall_self hδ0.le⟩⟩
  obtain ⟨y, hyZ, rfl⟩ := hx1
  rcases hx2 with ⟨y', hy', he⟩ | ⟨-, hy2⟩
  · exact hy' (Subtype.val_injective he ▸ hyZ)
  have h1 : δ ≤ dist (y : ℂ) a := not_lt.1 fun h => y.2.2 (mem_ball.2 h)
  have h2 : y ∈ L := le_antisymm (mem_closedBall.1 hy2) h1
  exact disjoint_left.1 hu h2 hyZ

/-- **The chart at one boundary continuum**, with the growth transfer. `W` is the component of the complement of the
continuum `K` which holds `z₀`; the chart is a conformal map of the disc, or of the punctured disc when `K` is bounded
and `W` is not, the form of the maps in `CollarOneSided`. -/
theorem exists_collar_chart {K : Set ℂ} (hK : IsClosed K) (hKc : IsPreconnected K) (hKn : K.Nontrivial) {z₀ : ℂ}
    (hz₀ : z₀ ∉ K) :
    ∃ D : Set ℂ, (D = ball 0 1 ∨ D = ball 0 1 \ {0}) ∧ ∃ g : ℂ → ℂ,
      IsConformalBijection g D (connectedComponentIn Kᶜ z₀) ∧
      ∀ (u : ℂ → ℝ) (C r : ℝ), r < 1 →
        (∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r, |u (g w)| ≤ C * (1 + Real.log (1 + ‖g w‖)
          + Real.log (1 + (infDist (g w) (frontier (connectedComponentIn Kᶜ z₀)))⁻¹))) →
        ∃ r' C' : ℝ, 0 ≤ r' ∧ r ≤ r' ∧ r' < 1 ∧ ∀ w ∈ ball (0 : ℂ) 1 \ closedBall 0 r',
          |u (g w)| ≤ C' * (1 + Real.log (1 / (1 - ‖w‖))) := by
  classical
  set W := connectedComponentIn Kᶜ z₀ with hW
  have hWo : IsOpen W := hK.isOpen_compl.connectedComponentIn
  have hWpc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hz₀W : z₀ ∈ W := mem_connectedComponentIn hz₀
  have hWK : K ⊆ Wᶜ := fun x hx hxW => connectedComponentIn_subset _ _ hxW hx
  have hcompl : IsPreconnected Wᶜ := r1d_isPreconnected_compl hK hKc hKn.nonempty hz₀
  have hLn : ∀ x : ℂ, 0 ≤ x.re → 0 ≤ Real.log (1 + ‖x‖) := fun x _ =>
    Real.log_nonneg (by linarith [norm_nonneg x])
  have hLd : ∀ (x : ℂ) (s : Set ℂ), 0 ≤ Real.log (1 + (infDist x s)⁻¹) := fun x s =>
    Real.log_nonneg (by have := inv_nonneg.2 (infDist_nonneg (x := x) (s := s)); linarith)
  have hL1 : ∀ x : ℂ, 0 ≤ Real.log (1 + ‖x‖) := fun x => Real.log_nonneg (by linarith [norm_nonneg x])
  by_cases hcase : Bornology.IsBounded K ∧ ¬ Bornology.IsBounded W
  swap
  · have hunb : ¬ Bornology.IsBounded Wᶜ := by
      intro hb
      by_cases hKb : Bornology.IsBounded K
      · have hWb : Bornology.IsBounded W := not_not.1 fun h => hcase ⟨hKb, h⟩
        exact NormedSpace.unbounded_univ ℝ ℂ (union_compl_self W ▸ hWb.union hb)
      · exact hKb (hb.subset hWK)
    have hWne : W ≠ univ := by
      intro h
      obtain ⟨k, hk⟩ := hKn.nonempty
      exact hWK hk (h ▸ mem_univ k)
    have hsq : QuantumZipper.CA.RMT.HasHoloSqrt W :=
      QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl hWo hWpc fun a ha hb =>
        hunb (hb.subset (hcompl.subset_connectedComponentIn ha Subset.rfl))
    obtain ⟨-, -, -, g, hg, hgd, -⟩ :=
      QuantumZipper.CA.RMT.riemann_mapping_of_hasHoloSqrt hWo hWpc ⟨z₀, hz₀W⟩ hWne hsq
    refine ⟨ball 0 1, Or.inl rfl, g, ⟨hgd, hg⟩, fun u C r hr hgrowth => ?_⟩
    set S : Set ℂ := g '' (ball 0 1 \ closedBall 0 (max r 0)) with hS
    obtain ⟨C', hC'⟩ := InteractingSLE.Sec6.exists_abs_comp_le_log_of_log_norm_growth hWo (f := g) ⟨hgd, hg⟩
      (Hh := S.indicator u) (K := |C|) (fun z _ => by
        have h0 : 0 ≤ 1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z (frontier W))⁻¹) := by
          linarith [hL1 z, hLd z (frontier W)]
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz]
          obtain ⟨w, hw, rfl⟩ := hz
          have hw' : w ∈ ball (0 : ℂ) 1 \ closedBall 0 r :=
            ⟨hw.1, fun h => hw.2 (closedBall_subset_closedBall (le_max_left _ _) h)⟩
          exact (hgrowth w hw').trans (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
        · rw [indicator_of_notMem hz, abs_zero]
          exact mul_nonneg (abs_nonneg _) h0)
    refine ⟨max r 0, C', le_max_right _ _, le_max_left _ _, max_lt hr one_pos, fun w hw => ?_⟩
    have := hC' w hw.1
    rwa [indicator_of_mem (show g w ∈ S from ⟨w, hw, rfl⟩)] at this
  · obtain ⟨hKb, hWu⟩ := hcase
    obtain ⟨a, haK, b₁, hb₁K, hab⟩ := hKn
    have haW : a ∉ W := hWK haK
    obtain ⟨M, hM0, hM⟩ := hKb.exists_pos_norm_le
    have hext : ∀ z : ℂ, M < ‖z‖ → z ∈ W := by
      have hE : IsPreconnected {z : ℂ | ‖z‖ ∈ Ioi M} :=
        r1d_isPreconnected_norm isPreconnected_Ioi (Ioi_subset_Ioi hM0.le)
      have hEK : {z : ℂ | ‖z‖ ∈ Ioi M} ⊆ Kᶜ := fun z hz h => absurd (hM z h) (not_le.2 hz)
      obtain ⟨y, hyW, hy⟩ : ∃ y ∈ W, M < ‖y‖ := by
        by_contra h
        push Not at h
        exact hWu (isBounded_iff_forall_norm_le.2 ⟨M, h⟩)
      intro z hz
      have h1 := hE.subset_connectedComponentIn (x := y) hy hEK
      rw [← connectedComponentIn_eq hyW] at h1
      exact h1 hz
    have hWc : IsCompact Wᶜ := by
      refine (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset hWo.isClosed_compl fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      exact not_lt.1 fun h => hz (hext z h)
    set W' : Set ℂ := {ζ : ℂ | ζ = 0 ∨ a + ζ⁻¹ ∈ W} with hW'def
    have hW' : ∀ ζ : ℂ, ζ ∈ W' ↔ ζ = 0 ∨ a + ζ⁻¹ ∈ W := fun ζ => Iff.rfl
    have h0W' : (0 : ℂ) ∈ W' := Or.inl rfl
    set ι : ℂ → ℂ := fun z => (z - a)⁻¹ with hι
    have hιa : ∀ z : ℂ, a + (ι z)⁻¹ = z := fun z => by simp [hι]
    have hιW : ∀ z ∈ W, ι z ∈ W' := fun z hz => Or.inr (by rw [hιa]; exact hz)
    have hne_a : ∀ z ∈ W, z ≠ a := fun z hz h => haW (h ▸ hz)
    have hfar : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < (M + ‖a‖ + 1)⁻¹ → a + ζ⁻¹ ∈ W := by
      intro ζ hζ0 hζ
      refine hext _ ?_
      have h1 : M + ‖a‖ + 1 < ‖ζ⁻¹‖ := by
        rw [norm_inv]
        exact (lt_inv_comm₀ (norm_pos_iff.2 hζ0) (by positivity)).1 hζ
      have h2 := norm_le_norm_add_norm_sub' ζ⁻¹ (-a)
      rw [sub_neg_eq_add, add_comm ζ⁻¹ a, norm_neg] at h2
      linarith
    have hr₁ : (0 : ℝ) < (M + ‖a‖ + 1)⁻¹ := by positivity
    have hW'o : IsOpen W' := by
      rw [isOpen_iff_mem_nhds]
      rintro ζ (rfl | hζ)
      · filter_upwards [ball_mem_nhds (0 : ℂ) hr₁] with x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · exact h0W'
        · exact Or.inr (hfar x hx0 (mem_ball_zero_iff.1 hx))
      · rcases eq_or_ne ζ 0 with rfl | hζ0
        · rw [inv_zero, add_zero] at hζ
          exact absurd hζ haW
        have h1 : ContinuousAt (fun x : ℂ => a + x⁻¹) ζ := continuousAt_const.add (continuousAt_inv₀ hζ0)
        filter_upwards [h1.preimage_mem_nhds (hWo.mem_nhds hζ)] with x hx
        exact Or.inr hx
    have hW'pc : IsPreconnected W' := by
      have h1 : IsPreconnected (ι '' W) := hWpc.image _
        ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (hne_a z hz))
      refine h1.subset_closure (t := W') ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hιW z hz
      · have h2 : ∀ x ∈ W', x ≠ 0 → x ∈ ι '' W := by
          intro x hx hx0
          refine ⟨a + x⁻¹, ((hW' x).1 hx).resolve_left hx0, ?_⟩
          simp [hι]
        intro x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < min ε (M + ‖a‖ + 1)⁻¹ :=
            ⟨min ε (M + ‖a‖ + 1)⁻¹ / 2, half_pos (lt_min hε hr₁), half_lt_self (lt_min hε hr₁)⟩
          have htn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht0.le]
          have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
          refine ⟨(t : ℂ), h2 _ (Or.inr (hfar _ ht' ?_)) ht', ?_⟩
          · rw [htn]; exact ht.trans_le (min_le_right _ _)
          · rw [dist_zero_left, htn]; exact ht.trans_le (min_le_left _ _)
        · exact subset_closure (h2 x hx hx0)
    have hb₁a : b₁ - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hW'ne : W' ≠ univ := by
      intro h
      have h1 : ι b₁ ∈ W' := h ▸ mem_univ _
      rcases (hW' _).1 h1 with h2 | h2
      · exact inv_ne_zero hb₁a h2
      · rw [hιa] at h2
        exact hWK hb₁K h2
    have hsq : QuantumZipper.CA.RMT.HasHoloSqrt W' :=
      QuantumZipper.CA.RMT.hasHoloSqrt_of_unbounded_compl hW'o hW'pc fun ζ hζ =>
        r1d_unbounded_inv hWo hWc hcompl haW hW' hζ
    obtain ⟨ψ, hψ, hψd, hψ0⟩ := LQGMetric.JordanMap.jm_riemann_normalized hW'o hW'pc h0W' hW'ne hsq
    have hψne : ∀ w ∈ ball (0 : ℂ) 1 \ {0}, ψ w ≠ 0 := by
      intro w hw h
      exact hw.2 (hψ.injOn hw.1 (mem_ball_self one_pos) (h.trans hψ0.symm))
    set g : ℂ → ℂ := fun w => a + (ψ w)⁻¹ with hg
    have hgW : MapsTo g (ball 0 1 \ {0}) W := fun w hw =>
      ((hW' _).1 (hψ.mapsTo hw.1)).resolve_left (hψne w hw)
    have hgbij : BijOn g (ball 0 1 \ {0}) W := by
      refine ⟨hgW, fun x hx y hy h => ?_, fun z hz => ?_⟩
      · exact hψ.injOn hx.1 hy.1 (inv_injective (add_left_cancel h))
      · obtain ⟨w, hw, hwz⟩ := hψ.surjOn (hιW z hz)
        refine ⟨w, ⟨hw, fun h => ?_⟩, ?_⟩
        · rw [mem_singleton_iff] at h
          rw [h, hψ0] at hwz
          exact inv_ne_zero (sub_ne_zero.2 (hne_a z hz)) hwz.symm
        · show a + (ψ w)⁻¹ = z
          rw [hwz, hιa]
    have hgd : DifferentiableOn ℂ g (ball 0 1 \ {0}) :=
      (differentiableOn_const a).add ((hψd.mono sdiff_subset).inv hψne)
    refine ⟨ball 0 1 \ {0}, Or.inr rfl, g, ⟨hgd, hgbij⟩, fun u C r hr hgrowth => ?_⟩
    obtain ⟨r', hr'def⟩ : ∃ r', r' = max r (1 / 2) := ⟨_, rfl⟩
    have hr'0 : 0 < r' := by rw [hr'def]; exact lt_of_lt_of_le one_half_pos (le_max_right _ _)
    have hr'1 : r' < 1 := by rw [hr'def]; exact max_lt hr (by norm_num)
    have hrr' : r ≤ r' := by rw [hr'def]; exact le_max_left _ _
    -- away from the centre `ψ` is away from zero
    obtain ⟨ε₀, hε₀, hε⟩ : ∃ ε₀ > 0, ball (0 : ℂ) ε₀ ⊆ ψ '' ball 0 r' := by
      have han : AnalyticAt ℂ ψ 0 := hψd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
      · exfalso
        obtain ⟨t, ht, htb⟩ := Metric.eventually_nhds_iff.1 (h.and (isOpen_ball.mem_nhds
          (mem_ball_self (x := (0 : ℂ)) one_pos)))
        have hs : (0 : ℝ) < t / 2 := half_pos ht
        have hsn : ‖((t / 2 : ℝ) : ℂ)‖ = t / 2 := by rw [norm_real, Real.norm_of_nonneg hs.le]
        obtain ⟨h1, h2⟩ := htb (y := ((t / 2 : ℝ) : ℂ)) (by rw [dist_zero_right, hsn]; linarith)
        exact ofReal_ne_zero.2 hs.ne' (hψ.injOn h2 (mem_ball_self one_pos) h1)
      · rw [hψ0] at h
        exact Metric.mem_nhds_iff.1 (h (image_mem_map (ball_mem_nhds 0 hr'0)))
    set A : Set ℂ := ball 0 1 \ closedBall 0 r' with hA
    have hA0 : ∀ w ∈ A, w ∈ ball (0 : ℂ) 1 \ {0} := fun w hw =>
      ⟨hw.1, fun h => hw.2 (by rw [mem_singleton_iff.1 h]; exact mem_closedBall_self hr'0.le)⟩
    have hψfar : ∀ w ∈ A, ε₀ ≤ ‖ψ w‖ := by
      intro w hw
      by_contra h
      obtain ⟨w', hw', he⟩ := hε (mem_ball_zero_iff.2 (not_le.1 h))
      have h1 : w' = w := hψ.injOn (ball_subset_ball hr'1.le hw') hw.1 he
      exact hw.2 (ball_subset_closedBall (h1 ▸ hw'))
    have hfr' : (frontier W').Nonempty := nonempty_frontier_iff.2 ⟨⟨0, h0W'⟩, hW'ne⟩
    have hfr : (frontier W).Nonempty := nonempty_frontier_iff.2 ⟨⟨z₀, hz₀W⟩, fun h => haW (h ▸ mem_univ a)⟩
    obtain ⟨β₀, hβ₀⟩ := hfr'
    set N : ℝ := ‖β₀‖ + 2 with hN
    have hN1 : 1 ≤ N := by rw [hN]; linarith [norm_nonneg β₀]
    -- the distance to the boundary, before and after the inversion
    have hdist : ∀ ζ ∈ W', ζ ≠ 0 → min (infDist ζ (frontier W')) 1 / (N * (1 + ‖ζ‖) ^ 2)
        ≤ infDist (a + ζ⁻¹) (frontier W) := by
      intro ζ hζW hζ0
      set d := infDist ζ (frontier W') with hd
      have hd0 : 0 ≤ d := infDist_nonneg
      have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
      have hdB : d ≤ ‖ζ‖ + ‖β₀‖ :=
        (infDist_le_dist_of_mem hβ₀).trans ((dist_eq_norm ζ β₀).le.trans (norm_sub_le _ _))
      have hmin0 : 0 ≤ min d 1 := le_min hd0 zero_le_one
      have hsq1 : 1 ≤ (1 + ‖ζ‖) ^ 2 := one_le_pow₀ (by linarith)
      refine (le_infDist hfr).2 fun b hb => ?_
      rw [hWo.frontier_eq] at hb
      rcases eq_or_ne b a with rfl | hba
      · rw [dist_eq_norm, add_sub_cancel_left, norm_inv, inv_eq_one_div]
        refine div_le_div₀ zero_le_one (min_le_right _ _) hζn ?_
        nlinarith [norm_nonneg ζ]
      have hba0 : b - a ≠ 0 := sub_ne_zero.2 hba
      set β := ι b with hβ
      have hβ0 : β ≠ 0 := inv_ne_zero hba0
      have hβfr : β ∈ frontier W' := by
        rw [hW'o.frontier_eq]
        refine ⟨?_, fun h => ?_⟩
        · have h1 : ContinuousWithinAt ι W b :=
            ((continuousAt_id.sub continuousAt_const).inv₀ hba0).continuousWithinAt
          refine closure_mono ?_ (h1.mem_closure_image hb.1)
          rintro _ ⟨z, hz, rfl⟩
          exact hιW z hz
        · rcases (hW' β).1 h with h2 | h2
          · exact hβ0 h2
          · rw [hβ, hιa] at h2
            exact hb.2 h2
      set t := dist ζ β with ht
      have hdt : d ≤ t := infDist_le_dist_of_mem hβfr
      have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ0
      have hβt : ‖β‖ ≤ ‖ζ‖ + t := by
        rw [ht, dist_comm, dist_eq_norm]
        exact norm_le_norm_add_norm_sub' β ζ
      have hzb : dist (a + ζ⁻¹) b = t / (‖ζ‖ * ‖β‖) := by
        have e : b = a + β⁻¹ := (hιa b).symm
        have h1 : dist (a + ζ⁻¹) (a + β⁻¹) = dist ζ β / (‖ζ‖ * ‖β‖) := by
          rw [dist_add_left, dist_inv_inv₀ hζ0 hβ0]
        rw [e]; exact h1
      rw [hzb]
      have h2 : d / (‖ζ‖ * (‖ζ‖ + d)) ≤ t / (‖ζ‖ * ‖β‖) := by
        have h3 : d / (‖ζ‖ * (‖ζ‖ + d)) ≤ t / (‖ζ‖ * (‖ζ‖ + t)) := by
          rw [div_le_div_iff₀ (mul_pos hζn (by linarith)) (mul_pos hζn (by linarith))]
          nlinarith [mul_le_mul_of_nonneg_left hdt (mul_nonneg hζn.le hζn.le)]
        refine h3.trans (div_le_div_of_nonneg_left (hd0.trans hdt) (mul_pos hζn hβn)
          (mul_le_mul_of_nonneg_left hβt hζn.le))
      refine le_trans ?_ h2
      refine div_le_div₀ hd0 (min_le_left _ _) (mul_pos hζn (by linarith)) ?_
      have h4 : ‖ζ‖ + d ≤ N * (1 + ‖ζ‖) := by
        rw [hN]; nlinarith [norm_nonneg β₀, norm_nonneg ζ]
      calc ‖ζ‖ * (‖ζ‖ + d) ≤ (1 + ‖ζ‖) * (N * (1 + ‖ζ‖)) :=
            mul_le_mul (by linarith) h4 (by linarith) (by linarith)
        _ = N * (1 + ‖ζ‖) ^ 2 := by ring
    set Z : ℝ := ‖a‖ + ε₀⁻¹ with hZ
    have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
    set K₀ : ℝ := |C| * (2 + Real.log (1 + Z) + Real.log (N + 1)) with hK₀
    have hlZ : 0 ≤ Real.log (1 + Z) := Real.log_nonneg (by linarith)
    have hlN : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
    have hK₀0 : 0 ≤ K₀ := mul_nonneg (abs_nonneg _) (by linarith)
    set S : Set ℂ := ψ '' A with hS
    set Hh : ℂ → ℝ := S.indicator (fun ζ => u (a + ζ⁻¹)) with hHh
    obtain ⟨C', hC'⟩ := InteractingSLE.Sec6.exists_abs_comp_le_log_of_log_norm_growth hW'o (f := ψ) ⟨hψd, hψ⟩
      (Hh := Hh) (K := K₀) (fun ζ hζW => by
        have h0 : 0 ≤ 1 + Real.log (1 + ‖ζ‖) + Real.log (1 + (infDist ζ (frontier W'))⁻¹) := by
          linarith [hL1 ζ, hLd ζ (frontier W')]
        by_cases hz : ζ ∈ S
        swap
        · rw [hHh, indicator_of_notMem hz, abs_zero]
          exact mul_nonneg hK₀0 h0
        rw [hHh, indicator_of_mem hz]
        obtain ⟨w, hw, rfl⟩ := hz
        have hw0 := hψne w (hA0 w hw)
        have hζn : 0 < ‖ψ w‖ := norm_pos_iff.2 hw0
        have hwA : w ∈ ball (0 : ℂ) 1 \ closedBall 0 r :=
          ⟨hw.1, fun h => hw.2 (closedBall_subset_closedBall hrr' h)⟩
        set ζ := ψ w with hζ
        set d := infDist ζ (frontier W') with hd
        have hd0 : 0 < d := by
          refine (isClosed_frontier.notMem_iff_infDist_pos ⟨β₀, hβ₀⟩).1 fun h => ?_
          rw [hW'o.frontier_eq] at h
          exact h.2 hζW
        have hmd : 0 < min d 1 := lt_min hd0 one_pos
        set X := min d 1 / (N * (1 + ‖ζ‖) ^ 2) with hX
        have hX0 : 0 < X := div_pos hmd (by positivity)
        have hzX : X ≤ infDist (a + ζ⁻¹) (frontier W) := hdist ζ hζW hw0
        have hzZ : ‖a + ζ⁻¹‖ ≤ Z := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_inv, hZ]
          exact add_le_add le_rfl (inv_anti₀ hε₀ (hψfar w hw))
        have h1 : Real.log (1 + ‖a + ζ⁻¹‖) ≤ Real.log (1 + Z) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 : Real.log (1 + (infDist (a + ζ⁻¹) (frontier W))⁻¹)
            ≤ Real.log (N + 1) + 2 * Real.log (1 + ‖ζ‖) + Real.log (1 + d⁻¹) := by
          have hXi : (infDist (a + ζ⁻¹) (frontier W))⁻¹ ≤ X⁻¹ := inv_anti₀ hX0 hzX
          have hm1 : (min d 1)⁻¹ ≤ 1 + d⁻¹ := by
            rcases le_total d 1 with h | h
            · rw [min_eq_left h]; linarith
            · rw [min_eq_right h, inv_one]; linarith [inv_nonneg.2 hd0.le]
          have hXb : X⁻¹ ≤ N * (1 + ‖ζ‖) ^ 2 * (1 + d⁻¹) := by
            rw [hX, inv_div, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hm1 (by positivity)
          have hbig : 1 ≤ (1 + ‖ζ‖) ^ 2 * (1 + d⁻¹) :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [norm_nonneg ζ]))
              (by linarith [inv_nonneg.2 hd0.le])
          have htot : 1 + (infDist (a + ζ⁻¹) (frontier W))⁻¹ ≤ (N + 1) * ((1 + ‖ζ‖) ^ 2 * (1 + d⁻¹)) := by
            have := hXi.trans hXb
            nlinarith
          have hp1 : (0 : ℝ) < 1 + ‖ζ‖ := by positivity
          have hp2 : (0 : ℝ) < 1 + d⁻¹ := by positivity
          refine (Real.log_le_log (by
            have := inv_nonneg.2 (infDist_nonneg (x := a + ζ⁻¹) (s := frontier W)); linarith) htot).trans_eq ?_
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hp2.ne', Real.log_pow]
          push_cast
          ring
        have hgw : g w = a + ζ⁻¹ := rfl
        have h3 := hgrowth w hwA
        rw [hgw] at h3
        have hl1 := hL1 ζ
        have hl2 := hLd ζ (frontier W')
        rw [← hd] at hl2
        have hl3 := hL1 (a + ζ⁻¹)
        have hl4 := hLd (a + ζ⁻¹) (frontier W)
        refine h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans ?_)
        rw [hK₀, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        nlinarith [mul_nonneg (add_nonneg hlZ hlN) (add_nonneg hl1 hl2)])
    refine ⟨r', C', hr'0.le, hrr', hr'1, fun w hw => ?_⟩
    have := hC' w hw.1
    rwa [hHh, indicator_of_mem (show ψ w ∈ S from ⟨w, hw, rfl⟩)] at this

end IGBlueprint.PrintedIV
