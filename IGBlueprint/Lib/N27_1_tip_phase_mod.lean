import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.ArcTurn

/-! Node 27.1, card 174. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem tip_phase_mod {e y : PlaneRay} {s t α : ℝ}
    (he : e.atTip s) (hy : y.atTip t) (hx : e.η s ≠ 0) (hz : y.η t ≠ 0)
    (ha : ArgOf α (e.η s / y.η t)) :
    ∃ n : ℤ, (e.tipLog s).im - ((y.tipLog t).im + α) = n * fullTurn := by
  have h1 : ArgOf (e.tipLog s).im (e.η s) := by
    have := N29_1.argOf_exp_im (e.tipLog s)
    rwa [N29_1.exp_tipLog he hx] at this
  have h2 : ArgOf (y.tipLog t).im (y.η t) := by
    have := N29_1.argOf_exp_im (y.tipLog t)
    rwa [N29_1.exp_tipLog hy hz] at this
  have h3 := N27_2.arg_mul h2 ha
  rw [mul_div_cancel₀ _ hz] at h3
  exact ArcTurn.argOf_sub h1 h3

end IGBlueprint.Lib.N27_1
