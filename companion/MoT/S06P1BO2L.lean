import MoT.S06P1BO2LA
import MoT.S06O2

/-!
# 6.O2L: the lateral field has vertical mean zero (text 08-crosscuts, last clause of Lemma 6.1)

Prefix `S06P1B`. The pairings with `ψ(x) χ_l(y)/π` tend to `∫ a₀ ψ`, and their variances tend to zero
(`tendsto_pair`), so by Fatou `∫ a₀ ψ = 0`; the averages at rational places decide, as `a₀` is continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1B

open S06O2

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {K : ℂ → ℂ → ℝ} {C θ : ℝ} {H : Ω → Fld quantumStrip}

theorem ae_test_zero (hK : Rough K C θ) (h0 : ∀ t t', ∀ y ∈ Ioo 0 π, ∫ y' in Ioo 0 π, K (pt2 t y) (pt2 t' y') = 0)
    (hH : S03F1.IsGauss quantumStrip K P H) {ψ : ℝ → ℝ} (hψ : Hor ψ) : ∀ᵐ ω ∂P, ∫ x, mode 0 (H ω) x * ψ x = 0 := by
  have := hH.prob
  have hs : ∀ l, SubG P (fun ω => H ω (bandTest 0 l ψ)) √|S03F1.pair K (bandTest 0 l ψ) (bandTest 0 l ψ)| := fun l =>
    subG_of_pair hH _ (by rw [Real.sq_sqrt (abs_nonneg _)]; exact le_abs_self _)
  have hm : ∀ l, AEMeasurable (fun ω => ENNReal.ofReal (H ω (bandTest 0 l ψ) ^ 2)) P := fun l =>
    (((S03F1.measurable_eval _).comp_aemeasurable hH.meas).pow_const 2).ennreal_ofReal
  have h1 : ∀ l, ∫⁻ ω, ENNReal.ofReal (H ω (bandTest 0 l ψ) ^ 2) ∂P ≤
      ENNReal.ofReal |S03F1.pair K (bandTest 0 l ψ) (bandTest 0 l ψ)| := fun l => by
    obtain ⟨h2, h3⟩ := (hs l).sq
    rw [← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    rw [Real.sq_sqrt (abs_nonneg _)] at h3
    exact ENNReal.ofReal_le_ofReal h3
  have h2 : Tendsto (fun l => ENNReal.ofReal |S03F1.pair K (bandTest 0 l ψ) (bandTest 0 l ψ)|) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_pair hK h0 hψ).abs
    simpa using h
  have hl : ∀ᵐ ω ∂P, Tendsto (fun l => H ω (bandTest 0 l ψ)) atTop (𝓝 (∫ x, mode 0 (H ω) x * ψ x)) := by
    filter_upwards [ae_modeGood_gauss hK hH] with ω a2
    exact a2.tendsto 0 hψ.smooth hψ.cpt
  have hX : AEMeasurable (fun ω => ∫ x, mode 0 (H ω) x * ψ x) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun l => (S03F1.measurable_eval _).comp_aemeasurable hH.meas) hl
  have h3 : ∫⁻ ω, ENNReal.ofReal ((∫ x, mode 0 (H ω) x * ψ x) ^ 2) ∂P = 0 := by
    have e : ∫⁻ ω, ENNReal.ofReal ((∫ x, mode 0 (H ω) x * ψ x) ^ 2) ∂P =
        ∫⁻ ω, liminf (fun l => ENNReal.ofReal (H ω (bandTest 0 l ψ) ^ 2)) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hl] with ω a
      exact (ENNReal.tendsto_ofReal (a.pow 2)).liminf_eq.symm
    rw [e]
    refine le_antisymm ((lintegral_liminf_le' hm).trans ?_) zero_le
    rw [← h2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall h1)
  filter_upwards [(lintegral_eq_zero_iff' (hX.pow_const 2).ennreal_ofReal).1 h3] with ω a
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 a) (sq_nonneg _))

/-- **Vertical mean zero** for a Gaussian field on the strip whose kernel has it. -/
theorem ae_mode_zero (hK : Rough K C θ) (h0 : ∀ t t', ∀ y ∈ Ioo 0 π, ∫ y' in Ioo 0 π, K (pt2 t y) (pt2 t' y') = 0)
    (hH : S03F1.IsGauss quantumStrip K P H) : ∀ᵐ ω ∂P, mode 0 (H ω) = 0 := by
  have h1 : ∀ᵐ ω ∂P, ∀ (k : ℕ) (x : ℚ), ∫ t, mode 0 (H ω) t * rho k (x - t) = 0 :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun x => ae_test_zero hK h0 hH ((fam_rho k).hor x)
  filter_upwards [h1, ae_modeGood_gauss hK hH] with ω a1 a2
  have hc := a2.continuous 0
  refine hc.ext_on Rat.denseRange_cast continuous_const ?_
  rintro _ ⟨x, rfl⟩
  show mode 0 (H ω) x = 0
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (x : ℝ))) ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  have h2 := rho_avg (k := k) (f := fun s => mode 0 (H ω) (x - s)) (hc.comp (continuous_const.sub continuous_id)) (c := mode 0 (H ω) x) (ε := ε)
    fun s hs hs' => by
      have h := hb (x := x - s) (by rw [Real.dist_eq]; simpa [abs_of_pos hs] using hs'.trans hk)
      rw [Real.dist_eq] at h; exact h.le
  have h3 : ∫ s, rho k s * mode 0 (H ω) (x - s) = 0 := by
    rw [← a1 k x, ← integral_sub_left_eq_self (fun t => mode 0 (H ω) t * rho k (x - t)) volume (x : ℝ)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show rho k s * mode 0 (H ω) (x - s) = mode 0 (H ω) (x - s) * rho k (x - (x - s))
    rw [sub_sub_cancel, mul_comm]
  rwa [h3, zero_sub, abs_neg] at h2

end

/-- **6.O2L, the lateral field has vertical mean zero.** -/
theorem lateral_mode_zero : ∀ᵐ Y ∂gaussField hWin latH, S06O2.mode 0 (S03F1.comp quantumStrip Complex.exp Y) = 0 := by
  by_cases h : ∃ P, IsGaussField hWin latH P
  · have h1 : S03F1.IsGauss hWin latH (gaussField hWin latH) id := by
      rw [S03F1.isGauss_id]; unfold gaussField; rw [dite_eq_left h]; exact h.choose_spec
    obtain ⟨C, θ, hr⟩ := rough_lat
    exact ae_mode_zero hr (fun t t' y hy => lat_mean t t' hy) (isGauss_comp conf_exp h1 fun z hz w hw =>
      pk_eq (points_strip ▸ hz) (points_strip ▸ hw))
  · unfold gaussField
    rw [dite_eq_right h, ae_dirac_eq]
    obtain ⟨T, h1, -⟩ := push_rule conf_exp
    have e : ∀ φ, S03F1.comp quantumStrip Complex.exp (0 : HField) φ = 0 := fun φ => by
      show pullAdd quantumStrip Complex.exp (fun _ => 0) (0 : HField) φ = _
      rw [h1 _ continuousOn_const]
      simp only [zero_mul, integral_zero, add_zero]; rfl
    show mode 0 (S03F1.comp quantumStrip Complex.exp (0 : HField)) = 0
    have e2 : ∀ x k, pre 0 k k (S03F1.comp quantumStrip Complex.exp (0 : HField)) x = 0 := fun x k => e _
    funext x
    simp only [mode, e2]
    exact tendsto_const_nhds.limUnder_eq

end MoT.S06P1B
