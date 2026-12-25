import MoT.S07HA
import MoT.SrfBase

/-!
# S07H, file B: the reverse flow in space and in the sample point

The flow is conformal, its derivative is `exp (lq u s z z)`; everything is jointly continuous on compact subdisks (`pr ρ` is the
projection onto the disk of radius `ρ`), and measurable for the σ-algebra which knows the driver up to `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped NNReal Real

namespace MoT.S07H

variable {u : ℝ → ℝ}

/-- The projection onto the closed disk of radius `ρ`. -/
def pr (ρ : ℝ) (z : ℂ) : ℂ := ((ρ / max ρ ‖z‖ : ℝ) : ℂ) * z

theorem continuous_pr {ρ : ℝ} (hρ : 0 < ρ) : Continuous (pr ρ) := by
  unfold pr
  refine (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun z => ?_)).mul continuous_id
  exact (lt_max_of_lt_left hρ).ne'

theorem pr_eq {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ) : pr ρ z = z := by
  rw [pr, max_eq_left hz, div_self hρ.ne', Complex.ofReal_one, one_mul]

theorem norm_pr_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : ‖pr ρ z‖ ≤ ρ := by
  have h0 : 0 < max ρ ‖z‖ := lt_max_of_lt_left hρ
  rw [pr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h0]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

theorem pr_mem {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) (z : ℂ) : pr ρ z ∈ D := mem_D.2 ((norm_pr_le hρ z).trans_lt h1)

attribute [irreducible] pr
attribute [local irreducible] fl

theorem fl_lip (hu : Continuous u) {z z' : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) (s : ℝ) :
    ‖fl u s z - fl u s z'‖ ≤ ‖z - z'‖ * Real.exp ((2 / ((1 - ρ) * (1 - ρ)) + 1) * |s|) := by
  have hD := mem_D.2 (hz.trans_lt hρ)
  have hD' := mem_D.2 (hz'.trans_lt hρ)
  have hC : 0 ≤ 2 / ((1 - ρ) * (1 - ρ)) + 1 := by have := mul_self_nonneg (1 - ρ); positivity
  rcases le_total s 0 with hs | hs
  · rw [fl_neg hu hD hs, fl_neg hu hD' hs]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  · rw [fl_sub hu hD hD' hs, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_lq_le hu hρ hz hz' s))

theorem continuous_fl_pr (hu : Continuous u) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) :
    Continuous fun p : ℝ × ℂ => fl u p.1 (pr ρ p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, z₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let b (p : ℝ × ℂ) : ℝ := ‖pr ρ p.2 - pr ρ z₀‖ * Real.exp ((2 / ((1 - ρ) * (1 - ρ)) + 1) * |p.1|) +
    ‖fl u p.1 (pr ρ z₀) - fl u s₀ (pr ρ z₀)‖
  have hb : Continuous b := by
    have h1 := continuous_pr hρ
    have h2 := continuous_fl hu (pr_mem hρ ‹_› z₀)
    fun_prop
  have hb0 : Tendsto b (𝓝 (s₀, z₀)) (𝓝 0) := by
    have := hb.tendsto (s₀, z₀)
    simpa [b] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hb0
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fl u p.1 (pr ρ z₀)) _).trans ?_
  exact add_le_add (fl_lip hu h1 (norm_pr_le hρ _) (norm_pr_le hρ _) _) le_rfl

theorem continuous_xr_pr (hu : Continuous u) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) :
    Continuous fun p : ℝ × ℂ => xr u p.1 (pr ρ p.2) :=
  (continuous_fl_pr hu hρ h1).mul (by unfold cis; fun_prop)

theorem norm_xr_pr (hu : Continuous u) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) (s : ℝ) (z : ℂ) : ‖xr u s (pr ρ z)‖ < 1 :=
  ((norm_xr_le hu (pr_mem hρ h1 z) s).trans (norm_pr_le hρ z)).trans_lt h1

theorem continuous_EE_pr (hu : Continuous u) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) :
    Continuous fun p : (ℂ × ℂ) × ℝ => EE (xr u p.2 (pr ρ p.1.1)) (xr u p.2 (pr ρ p.1.2)) := by
  have hx := continuous_xr_pr hu hρ h1
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h := continuousAt_EE (norm_xr_pr hu hρ h1 p.2 p.1.1) (norm_xr_pr hu hρ h1 p.2 p.1.2)
  exact h.comp (f := fun p : (ℂ × ℂ) × ℝ => (xr u p.2 (pr ρ p.1.1), xr u p.2 (pr ρ p.1.2)))
    ((hx.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
      (hx.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).continuousAt

/-- `lq` is jointly continuous in the two points. -/
theorem continuous_lq_pr (hu : Continuous u) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) (s : ℝ) :
    Continuous fun p : ℂ × ℂ => lq u s (pr ρ p.1) (pr ρ p.2) := by
  unfold lq
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (p : ℂ × ℂ) (r : ℝ) => EE (xr u r (pr ρ p.1)) (xr u r (pr ρ p.2))) (continuous_EE_pr hu hρ h1) 0 s).neg

attribute [local irreducible] lq

theorem hasDerivAt_of_factor {f G : ℂ → ℂ} {z : ℂ} (hG : ContinuousAt G z) (h : ∀ᶠ z' in 𝓝 z, f z' - f z = (z' - z) * G z') :
    HasDerivAt f (G z) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hG.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with z' h2 h3
  rw [slope_def_field, h3, mul_div_cancel_left₀ _ (sub_ne_zero.2 h2)]

/-- The derivative of the flow. -/
theorem hasDerivAt_fl (hu : Continuous u) {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fl u s) (Complex.exp (lq u s z z)) z := by
  obtain ⟨ρ, hzρ, h1⟩ := exists_between (mem_D.1 hz)
  have hρ : 0 < ρ := (norm_nonneg z).trans_lt hzρ
  have hc : Continuous fun z' => lq u s (pr ρ z') (pr ρ z) :=
    (continuous_lq_pr hu hρ h1 s).comp (continuous_id.prodMk continuous_const)
  have h : HasDerivAt (fl u s) (Complex.exp (lq u s (pr ρ z) (pr ρ z))) z := hasDerivAt_of_factor (f := fl u s) (G := fun z' => Complex.exp (lq u s (pr ρ z') (pr ρ z))) (z := z)
    hc.cexp.continuousAt (by
      filter_upwards [Metric.ball_mem_nhds z (sub_pos.2 hzρ)] with z' h3
      have h4 : ‖z'‖ ≤ ρ := by
        have := norm_sub_norm_le z' z
        rw [Metric.mem_ball, dist_eq_norm] at h3; linarith
      rw [pr_eq hρ h4, pr_eq hρ hzρ.le]
      exact fl_sub hu (mem_D.2 (h4.trans_lt h1)) hz hs)
  rw [pr_eq hρ hzρ.le] at h
  exact h

theorem points_dWin : points dWin = D := by
  show interior D = D
  exact Metric.isOpen_ball.interior_eq

theorem conf_fl (hu : Continuous u) {s : ℝ} (hs : 0 ≤ s) : Conf (fl u s) dWin dWin := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [points_dWin]
  · exact fun z hz => (hasDerivAt_fl hu hz hs).differentiableAt.differentiableWithinAt
  · intro z hz z' hz' h
    have := fl_sub hu hz hz' hs
    rw [h, sub_self] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right (Complex.exp_ne_zero _))
  · exact fun z hz => (fl_mem hu hz s).1

end MoT.S07H
