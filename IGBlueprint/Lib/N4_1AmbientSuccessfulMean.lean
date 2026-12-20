import IGBlueprint.Lib.N4_1AmbientTestedPoisson
import IGBlueprint.Lib.N4_1AmbientCoefficientClip

/-! The local tested integral agrees with the full observation integral
on every sample where the comparison stop is successful. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} {σ T : Ω → ℝ≥0}

theorem ambient_successful_mean (ξ : HTest) {I J : Ω → ℝ}
    (hI : TendstoInMeasure P (predSum (stoppedProcess B (stopE σ)) (ambientTestedPoisson W σ ξ)) atTop I)
    (hJ : TendstoInMeasure P (predSum (stoppedProcess B (stopE T)) (ambientTestedPoisson W T ξ)) atTop J)
    (hσ : Measurable σ) (hT : Measurable T) :
    ∀ᵐ ω ∂P, σ ω=T ω → I ω=J ω := by
  let A := {ω | σ ω=T ω}
  have hA : MeasurableSet A := measurableSet_eq_fun hσ hT
  let ν := P.restrict A
  have hI' := ambient_tendstoInMeasure_of_le (ν:=ν) Measure.restrict_le_self hI
  have hJ' := ambient_tendstoInMeasure_of_le (ν:=ν) Measure.restrict_le_self hJ
  have he (n : ℕ) : predSum (stoppedProcess B (stopE σ)) (ambientTestedPoisson W σ ξ) n =ᵐ[ν]
      predSum (stoppedProcess B (stopE T)) (ambientTestedPoisson W T ξ) n := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    have hEq : σ ω=T ω := hω
    have hc : ∀ u, ambientTestedPoisson W σ ξ ω u=ambientTestedPoisson W T ξ ω u := by
      intro u
      simp [ambientTestedPoisson,ambientProtectedCoeff,hEq]
    unfold predSum elemSum coef
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · unfold N2_2Avg.avgB
      congr 1
      exact intervalIntegral.integral_congr (fun u _ => hc u)
    · simp [stoppedProcess,stopE,hEq]
  exact (ae_restrict_iff' hA).1 (tendstoInMeasure_ae_unique (hI'.congr_left he) hJ')

end IGBlueprint.Lib.N4_1
