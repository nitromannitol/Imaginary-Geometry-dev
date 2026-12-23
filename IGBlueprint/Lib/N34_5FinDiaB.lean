import IGBlueprint.Lib.N34_5FinDiaA
import InteractingSLE.Spec.Sobolev.CondMean

/-!
# Node 34.5, step `DiamStep`: few radii and few circles come close to a point

`rad_meas`: the radii of the disk on which `f` comes from the distance `β` to the distance `α` of `p` have small measure.
`circ_meas`: the same for the circles, if one radius stays at the distance `β`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N74_1Area

variable {f : ℂ → ℂ} {p : ℂ} {α β r₀ : ℝ}

theorem norm_pz (r θ : ℝ) : ‖pz 0 r θ‖ = |r| := by
  unfold pz
  rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one, mul_one]

theorem pz_mem {r : ℝ} (θ : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : pz 0 r θ ∈ D :=
  mem_ball_zero_iff.2 (by rwa [norm_pz, abs_of_nonneg h0])

theorem pz_polar (z : ℂ) : pz 0 ‖z‖ z.arg = z := by
  unfold pz
  rw [zero_add]
  push_cast
  exact Complex.norm_mul_cos_add_sin_mul_I z

theorem radius_diff (θ : ℝ) : ContDiff ℝ 1 fun r : ℝ => pz 0 r θ := by
  unfold pz
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem radius_deriv (r θ : ℝ) : ‖deriv (fun r : ℝ => pz 0 r θ) r‖ₑ = 1 := by
  have h : HasDerivAt (fun r : ℝ => pz 0 r θ) (1 * (Real.cos θ + Real.sin θ * Complex.I)) r := by
    unfold pz
    exact ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const _).const_add 0
  rw [h.deriv, one_mul, ← ofReal_norm, Complex.norm_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one, ENNReal.ofReal_one]

/-- Markov, from a bound of the square of the length. -/
theorem markov {g : ℝ → ℝ≥0∞} {μ : Measure ℝ} (hg : Measurable g) {B : Set ℝ} {k L e : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hI : ∫⁻ x, g x ∂μ ≤ ENNReal.ofReal (e * L)) (hB : ∀ x ∈ B, ENNReal.ofReal (k * L ^ 2) ≤ g x) :
    μ B ≤ ENNReal.ofReal (e / (k * L)) := by
  have h0 : 0 < k * L ^ 2 := by positivity
  refine (measure_mono hB).trans ((meas_ge_le_lintegral_div hg.aemeasurable (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hI _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos h0]
  congr 1
  field_simp

variable (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) (hα : 0 < α) (hαβ : α < β)
include hf hα

theorem gm_circ (r : ℝ) : Measurable fun θ => gm f p α β (pz 0 r θ) ^ 2 :=
  ((gm_meas hf hα).comp (continuous_pz' 0 r).measurable).pow_const 2

theorem gm_rad (θ : ℝ) : Measurable fun r => gm f p α β (pz 0 r θ) ^ 2 :=
  ((gm_meas hf hα).comp (radius_diff θ).continuous.measurable).pow_const 2

theorem polar_meas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * gm f p α β (pz 0 q.1 q.2) ^ 2 :=
  (ENNReal.measurable_ofReal.comp measurable_fst).mul (((gm_meas hf hα).comp (continuous_pz 0).measurable).pow_const 2)

include hi hαβ

theorem polar_energy (h0 : 0 < r₀) : ∫⁻ r in Ioo r₀ 1, ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal r * gm f p α β (pz 0 r θ) ^ 2 ≤
    ENNReal.ofReal (2 * π * Real.log (β / α)) := by
  refine le_trans (le_of_eq ?_) ((polar_le _ ((gm_meas (p := p) (β := β) hf hα).pow_const 2) 0 (b := 1) h0.le).trans (gm_energy hf hi hα hαβ))
  refine lintegral_congr fun r => ?_
  rw [← lintegral_const_mul _ (gm_circ hf hα r), restrict_Ioo_eq_restrict_Ioc]

/-- **Few radii come close to `p`.** -/
theorem rad_meas (h0 : 0 < r₀) (h1 : r₀ < 1) (hc : ∀ z, ‖z‖ = r₀ → β ≤ ‖f z - p‖) :
    volume {θ ∈ Ioc (-π) π | ∃ t ∈ Ico r₀ 1, ‖f (pz 0 t θ) - p‖ ≤ α} ≤ ENNReal.ofReal (2 * π / (r₀ * Real.log (β / α))) := by
  have hL : 0 < Real.log (β / α) := Real.log_pos ((one_lt_div hα).2 hαβ)
  have hm := polar_meas (p := p) (β := β) hf hα
  have hs : {θ ∈ Ioc (-π) π | ∃ t ∈ Ico r₀ 1, ‖f (pz 0 t θ) - p‖ ≤ α} ⊆ Ioc (-π) π := sep_subset _ _
  rw [← Measure.restrict_eq_self _ hs]
  refine markov (g := fun θ => ∫⁻ r in Ioo r₀ 1, ENNReal.ofReal r * gm f p α β (pz 0 r θ) ^ 2)
    (Measurable.lintegral_prod_left' (μ := volume.restrict (Ioo r₀ 1)) hm) h0 hL ?_ ?_
  · rw [lintegral_lintegral_swap (by exact (hm.comp measurable_swap).aemeasurable)]
    exact polar_energy hf hi hα hαβ h0
  · rintro θ ⟨-, t, ht, h⟩
    have h2 := gm_length (c := fun r => pz 0 r θ) (a := r₀) (b := 1) (x := r₀) (y := t) hf hα hαβ (radius_diff θ) ⟨le_rfl, h1.le⟩ ⟨ht.1, ht.2.le⟩
      (fun r hr => by rw [uIcc_of_le ht.1] at hr; exact pz_mem θ (h0.le.trans hr.1) (hr.2.trans_lt ht.2))
      (hc _ (by rw [norm_pz, abs_of_pos h0])) h
    simp only [radius_deriv] at h2
    rw [← setLIntegral_congr Ioo_ae_eq_Icc] at h2
    have h3 := InteractingSLE.Sobolev.sq_lintegral_mul_le' (volume.restrict (Ioo r₀ 1)) (f := fun r => gm f p α β (pz 0 r θ)) (g := fun _ => 1)
      ((gm_meas hf hα).comp (radius_diff θ).continuous.measurable).aemeasurable aemeasurable_const
    have h4 : ∫⁻ _ in Ioo r₀ 1, (1 : ℝ≥0∞) ^ 2 ≤ 1 := by
      rw [lintegral_const, one_pow, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [ENNReal.ofReal_mul h0.le, ENNReal.ofReal_pow hL.le]
    refine (mul_le_mul_right ((pow_le_pow_left₀ zero_le h2 2).trans (h3.trans ((mul_le_mul_right h4 _).trans (mul_one _).le))) _).trans ?_
    rw [← lintegral_const_mul _ (gm_rad hf hα θ)]
    exact setLIntegral_mono' measurableSet_Ioo fun r hr => mul_le_mul_left (ENNReal.ofReal_le_ofReal hr.1.le) _

/-- **Few circles come close to `p`**, if one radius does not. -/
theorem circ_meas (h0 : 0 < r₀) {θ₀ : ℝ} (hθ : θ₀ ∈ Ioc (-π) π) (hc : ∀ t ∈ Ioo r₀ 1, β ≤ ‖f (pz 0 t θ₀) - p‖) :
    volume {t ∈ Ioo r₀ 1 | ∃ θ ∈ Ioc (-π) π, ‖f (pz 0 t θ) - p‖ ≤ α} ≤ ENNReal.ofReal (4 * π ^ 2 / Real.log (β / α)) := by
  have hL : 0 < Real.log (β / α) := Real.log_pos ((one_lt_div hα).2 hαβ)
  have hm := polar_meas (p := p) (β := β) hf hα
  have hs : {t ∈ Ioo r₀ 1 | ∃ θ ∈ Ioc (-π) π, ‖f (pz 0 t θ) - p‖ ≤ α} ⊆ Ioo r₀ 1 := sep_subset _ _
  have hπ := Real.pi_pos
  rw [← Measure.restrict_eq_self _ hs]
  have e : 4 * π ^ 2 / Real.log (β / α) = 2 * π / ((2 * π)⁻¹ * Real.log (β / α)) := by field_simp; ring
  rw [e]
  refine markov (g := fun r => ∫⁻ θ in Ioc (-π) π, ENNReal.ofReal r * gm f p α β (pz 0 r θ) ^ 2)
    (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc (-π) π)) hm) (by positivity) hL (polar_energy hf hi hα hαβ h0) ?_
  rintro r ⟨hr, θ, hθ', h⟩
  have hr0 := h0.trans hr.1
  have hd : ∀ θ, ‖deriv (pz 0 r) θ‖ₑ = ENNReal.ofReal r := fun θ => by
    rw [(hasDerivAt_pz 0 r θ).deriv, ← ofReal_norm, norm_deriv_pz, abs_of_pos hr0]
  have h2 := gm_length (c := pz 0 r) (a := -π) (b := π) hf hα hαβ (contDiff_pz 0 r) ⟨hθ.1.le, hθ.2⟩ ⟨hθ'.1.le, hθ'.2⟩
    (fun x _ => pz_mem x hr0.le hr.2) (hc r hr) h
  simp only [hd] at h2
  rw [← setLIntegral_congr Ioc_ae_eq_Icc] at h2
  have h3 := InteractingSLE.Sobolev.sq_lintegral_mul_le' (volume.restrict (Ioc (-π) π)) (f := fun θ => gm f p α β (pz 0 r θ))
    (g := fun _ => ENNReal.ofReal r) ((gm_meas hf hα).comp (continuous_pz' 0 r).measurable).aemeasurable aemeasurable_const
  have h4 : ∫⁻ _ in Ioc (-π) π, ENNReal.ofReal r ^ 2 ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal r := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : r ^ 2 ≤ r := by nlinarith [hr.2]
    nlinarith
  have h5 := (pow_le_pow_left₀ zero_le h2 2).trans (h3.trans (mul_le_mul_right h4 _))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hL.le,
    lintegral_const_mul _ (gm_circ hf hα r)]
  refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
  have h6 : ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (2 * π) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc _ = (ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (2 * π)) * (ENNReal.ofReal r * ∫⁻ θ in Ioc (-π) π, gm f p α β (pz 0 r θ) ^ 2) := by ring
    _ = _ := by rw [h6, one_mul]

end IGBlueprint.Lib.N34_5Fin
