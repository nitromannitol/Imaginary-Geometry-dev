import IGBlueprint.Lib.N2_2Brown
import IGBlueprint.Lib.N4_1ItoStop

/-! A continuous Brownian innovation on the original or sampled
filtration has the actual square-martingale data at every stop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

theorem ambient_continuous_brownian_sqMart {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime F τ) :
    IsSqMart F P (stoppedProcess B τ) (clockA τ) := by
  haveI := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  haveI := Girsanov.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hm := ProbabilityTheory.IsPreBrownianReal.isMartingale B F P
  have hq : Martingale (fun t ω => B t ω ^ 2 - (t : ℝ)) F P :=
    ProbabilityTheory.IsFilteredPreBrownian.squareSubTime_isMartingale
  have hs := Martingale.stoppedProcess_of_rightContinuous hm
      (fun ω t => (hBc ω).continuousWithinAt) hτ
  have hsq : Martingale (fun t ω => stoppedProcess B τ t ω ^ 2-clockA τ t ω) F P := by
    have he : (fun t ω => stoppedProcess B τ t ω ^ 2-clockA τ t ω) =
      stoppedProcess (fun t ω => B t ω ^ 2-(t:ℝ)) τ := by
      funext t ω
      simp only [stoppedProcess,clockA,untopA_min_coe_toReal]
    rw [he]
    exact Martingale.stoppedProcess_of_rightContinuous hq
      (fun ω t => (((hBc ω).pow 2).sub NNReal.continuous_coe).continuousWithinAt) hτ
  refine ⟨hs,hsq,fun t => ?_⟩
  refine (memLp_two_iff_integrable_sq (hs.integrable t).aestronglyMeasurable).2 ?_
  exact ((hsq.integrable t).add (integrable_clockA hτ.measurable' t)).congr
    (ae_of_all _ fun ω => by simp)

end IGBlueprint.Lib.N4_1
