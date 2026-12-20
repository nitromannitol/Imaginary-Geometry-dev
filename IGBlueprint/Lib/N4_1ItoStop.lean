import IGBlueprint.Lib.SemimartStop
import InteractingSLE.Spec.Sec2.GirsanovDensity
import MathFin.Probability.Brownian.BrownianMartingale

/-! The unit bracket density is cut at the very same stop as the driver. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart

theorem integral_stopped_unit (r t : ℝ≥0) :
    (∫ u in (0 : ℝ)..t, cut r (fun _ => 1) u) = ↑(min t r) := by
  rw [integral_cut measurable_const (K := 1) zero_le_one
    (fun _ => by simp) (show (0 : ℝ) ≤ t from t.2) (show (0 : ℝ) ≤ r from r.2), intervalIntegral.integral_const]
  simp [NNReal.coe_min]

theorem stopped_driver_pair {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) :
    Martingale (fun t ω => B (min t (σ ω)) ω) 𝓕 P ∧
      Martingale (fun t ω => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω))) 𝓕 P := by
  haveI := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  haveI := Girsanov.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hm := ProbabilityTheory.IsPreBrownianReal.isMartingale B 𝓕 P
  have hq : Martingale (fun t ω => B t ω ^ 2 - (t : ℝ)) 𝓕 P :=
    ProbabilityTheory.IsFilteredPreBrownian.squareSubTime_isMartingale
  exact ⟨martingale_stop hm hBc hσ, martingale_stop hq
    (fun ω => ((hBc ω).pow 2).sub NNReal.continuous_coe) hσ⟩

end IGBlueprint.Lib.N4_1
