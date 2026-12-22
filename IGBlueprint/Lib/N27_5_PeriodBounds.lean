import IGBlueprint.CommonGate
import IGBlueprint.Lib.N42_1Angle

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem period_bounds {k : ℝ} (hk : flowing k) :
    0 < period k ∧ period k < 4 * lam k := by
  have hL : 0 < lam k := by
    have := hk.1
    unfold lam InteractingSLE.sleLambda
    positivity
  have h1 := N42_1Angle.chi_lam_ratio hk.1
  rw [← mul_div_assoc, div_eq_iff hL.ne'] at h1
  unfold avoid at h1
  have h2 : period k = (4-k) * lam k := by
    unfold period
    linear_combination 2 * h1
  rw [h2]
  refine ⟨mul_pos (by linarith [hk.2]) hL, ?_⟩
  nlinarith [mul_pos hk.1 hL]
