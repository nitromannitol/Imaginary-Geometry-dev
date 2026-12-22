import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankPrincipal

/-! 27.1: the bank angle is continuous along a nonvanishing path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankContinuous {w : unitInterval → ℂ} (hw : Continuous w) (hn : ∀ t, w t ≠ 0) (e : Side) :
    Continuous fun t => bankAngle e (w t) := by

  unfold bankAngle
  exact continuous_const.mul (Real.continuous_arccos.comp
    ((Complex.continuous_re.comp hw).div hw.norm fun t => norm_ne_zero_iff.2 (hn t)))

end IGBlueprint.Lib.N27_1
