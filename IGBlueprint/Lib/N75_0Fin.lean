import IGBlueprint.Lib.N75_0FinDrift
import IGBlueprint.Lib.N75_0FinSpiral
import IGBlueprint.Lib.N75_0FinTime

/-! # Node 75.0: first visits and the reciprocal driver

`corrected : Corrected` has no hypotheses. `absolute` is the bound at first visits with one constant for all parameters. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1

/-- The boundary correction at a first visit is bounded by an absolute constant. -/
theorem correction_le (hA : AccessStep) (hS : SpiralStep) : ∃ C > (0 : ℝ), ∀ e : PlaneRay, e.generated → ∀ T, e.η T ≠ 0 →
    (∀ t < T, ‖e.η t‖ < ‖e.η T‖) → Real.log (‖e.η T‖ / 4) ≤ T → |e.reciprocalCorrection T| ≤ C := by
  obtain ⟨C, hC, H⟩ := hS
  refine ⟨C, hC, fun e hg T hη hlt hT => ?_⟩
  obtain ⟨hsub, g, hgD, hgt⟩ := hA e hg T hη hlt
  have hat := atTip_of_generated hg T
  have hK := zero_mem_trace e T
  set R := ‖e.η T‖
  have hR : 0 < R := norm_pos_iff.2 hη
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set ℓ := logAt D (diskB T (e.inv T)) 0 0
  obtain ⟨hℓd, hℓ0, hℓe⟩ := logAt_diskB hat.1 hK
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hder : deriv (fun z => (R : ℂ) * recip (e.inv T) z) 0 = R * (Real.exp (-T) : ℂ) := by
    rw [deriv_const_mul _ ((differentiableOn_recip hat.1 hK).differentiableAt (Metric.isOpen_ball.mem_nhds h0D))]
    exact congrArg _ hat.1.2.2
  have hbd := H (fun z => (R : ℂ) * recip (e.inv T) z) ℓ ((differentiableOn_recip hat.1 hK).const_mul _)
    (fun a ha b hb h => injOn_recip hat.1 hK ha hb (mul_left_cancel₀ hRc h)) (by simp [recip_zero hat.1])
    (by rw [hder]; exact mul_ne_zero hRc (by exact_mod_cast (Real.exp_pos _).ne'))
    (by
      rw [hder, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
      have := (Real.log_le_iff_le_exp (by positivity)).1 hT
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith)
    (fun y hy => by
      have h1 : y / R ∈ Metric.ball (0 : ℂ) R⁻¹ := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_eq_mul_inv]
        exact mul_lt_of_lt_one_left (inv_pos.2 hR) (mem_ball_zero_iff.1 hy)
      obtain ⟨z, hz, h2⟩ := hsub h1
      exact ⟨z, hz, by show (R : ℂ) * recip (e.inv T) z = y; rw [h2, mul_div_cancel₀ _ hRc]⟩)
    hℓd hℓ0
    (fun z hz => by
      show Complex.exp (ℓ z) * ((R : ℂ) * recip (e.inv T) z) = _
      by_cases hz0 : z = 0
      · rw [hz0, recip_zero hat.1]; simp
      · have h1 := diskB_ne_zero (t := T) hat.1 hK hz
        rw [diskB_of_ne hz0] at h1
        have h2 : localCoord (e.inv T) z ≠ 0 := right_ne_zero_of_mul h1
        rw [hℓe z hz, diskB_of_ne hz0, hder, recip_apply]
        have h3 : localCoord (e.inv T) z * (value (e.inv T (pt z)))⁻¹ = 1 := mul_inv_cancel₀ h2
        linear_combination ((Real.exp (-T) : ℂ) * z * R) * h3)
  -- the limit along the access
  have hp : cis (-e.U T) ∈ closure D := RadSew.mem_closure_D_cis _
  have hfp : e.inv T (pt (cis (-e.U T))) = pt (e.η T) := by
    have := hat.2
    rwa [cpt, PlaneRay.w, cis_neg_fracTurn] at this
  have hlim := (bdLog_props hat.1 hK hp hη hfp).2.2
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT one_pos
  have hgt' : Tendsto g (𝓝[<] 1) (𝓝[D] (cis (-e.U T))) :=
    tendsto_nhdsWithin_iff.2 ⟨hgt, hev.mono fun r hr => (hgD r hr).1⟩
  have hl := ((Complex.continuous_im.tendsto _).comp (hlim.comp hgt')).abs
  rw [reciprocalCorrection_eq]
  refine le_of_tendsto hl (hev.mono fun r hr => ?_)
  refine hbd (g r) (hgD r hr).1 ?_
  show ‖(R : ℂ) * recip (e.inv T) (g r)‖ < 1
  rw [(hgD r hr).2, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hr.1,
    mul_div_cancel₀ _ hR.ne']
  exact hr.2

theorem center_le {e : PlaneRay} (hg : e.generated) {ρ : ℝ} (hρ : -2 < ρ) (t : ℝ) :
    |e.reciprocalCenter ρ t-e.reciprocalU t| ≤ fullTurn*|ρ|/(ρ+2) := by
  have hX := ((hg t).2.2.2 t le_rfl).1
  have h2 : 0 < ρ + 2 := by linarith
  have h1 : e.reciprocalCenter ρ t - e.reciprocalU t = ρ * (fullTurn - e.X t) / (ρ + 2) := by
    simp only [PlaneRay.reciprocalCenter, PlaneRay.reciprocalGap]; ring
  rw [h1, abs_div, abs_mul, abs_of_pos h2, abs_of_nonneg (by linarith [hX.2] : 0 ≤ fullTurn - e.X t), mul_comm]
  gcongr
  linarith [hX.1]

/-- First visits with one constant for all parameters and all generated rays which go to infinity. -/
theorem absolute (hL : LiftStep) (hT : TimeStep) (hA : AccessStep) (hS : SpiralStep) : ∃ C > (0 : ℝ), ∀ e : PlaneRay, e.generated →
    Tendsto e.η atTop (Bornology.cobounded ℂ) → ∀ θ, negativeAngle e θ → ∃ b₀,
      (∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀) ∧
      ∀ R > 0, let T := e.firstRadius R
        Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧ |θ T-e.reciprocalU T-b₀| ≤ C := by
  obtain ⟨C, hC, H⟩ := correction_le hA hS
  refine ⟨C, hC, fun e hg hinf θ hθ => ?_⟩
  obtain ⟨b₀, hb⟩ := hL e hg θ hθ
  refine ⟨b₀, hb, fun R hR => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hT e hg hinf R hR
  refine ⟨h1, h2, ?_⟩
  have h5 := H e hg (e.firstRadius R) (hθ.2 _).1 (by rw [h3]; exact h4) (by rw [h3]; exact h1)
  rw [← hb (e.firstRadius R), show ∀ a b c : ℝ, a - b - (a - b + c) = -c by intros; ring, abs_neg]
  exact h5

theorem corrected_of (hD : DriftStep) (hL : LiftStep) (hT : TimeStep) (hA : AccessStep) (hS : SpiralStep) : Corrected := by
  intro q ρ μ hq hρ P
  refine ⟨fun s => ?_, ?_⟩
  · obtain ⟨B, hBm, hB, he⟩ := hD q ρ μ hq hρ s
    refine ⟨⟨PlaneRay, inferInstance, wpLaw q ρ μ⟩, B, hB, ?_, ?_⟩
    · exact (Measurable.of_eval fun t => ((((hBm t).const_mul _).add_const _).const_mul _).div_const _).aemeasurable
    · exact congrArg (fun F => (wpLaw q ρ μ).map F) (funext fun e => funext fun t => (he e t).symm)
  · obtain ⟨C, hC, H⟩ := absolute hL hT hA hS
    refine ⟨C, hC, ?_⟩
    filter_upwards [N38_6Fin.wp_reg μ hq hρ] with e he
    exact ⟨center_le he.1 hρ, H e he.1 he.2.1⟩

/-- **Node 75.0.** -/
theorem corrected : Corrected := corrected_of driftStep liftStep timeStep accessStep spiralStep

end IGBlueprint.Lib.N75_0Fin
