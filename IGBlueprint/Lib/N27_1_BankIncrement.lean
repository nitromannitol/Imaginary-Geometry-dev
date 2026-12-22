import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankContinuous
import IGBlueprint.Lib.N27_1_BankCircle
import IGBlueprint.Lib.N4_2
import IGBlueprint.Lib.N4_2Core

/-! 27.1: the increment of a lift of a quotient through the bank angles. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankIncrement {e : Side} {u v : unitInterval → ℂ} {B : unitInterval → ℝ}
    (cu : Continuous u) (cv : Continuous v) (cb : Continuous B)
    (nu : ∀ t, u t ≠ 0) (nv : ∀ t, v t ≠ 0)
    (hu : ∀ t, (u t).im ≤ 0) (hv : ∀ t, 0 ≤ e.sign * (v t).im)
    (hb : ∀ t, ArgOf (B t) (v t / u t)) :
    B 1 - B 0 = (bankAngle e (v 1) - bankAngle .left (u 1)) -
      (bankAngle e (v 0) - bankAngle .left (u 0)) := by

  have cV := BankContinuous cv nv e
  have cU := BankContinuous cu nu .left
  refine N4_2.increment_eq cb (cV.sub cU) (fun t => ?_)
  have h1 := BankCircle e (nv t) (hv t)
  have h2 := BankCircle .left (nu t) (show 0 ≤ Side.sign .left * (u t).im by
    simp only [Side.sign]
    linarith [hu t])
  show Circle.exp (B t) = Circle.exp (bankAngle e (v t) - bankAngle .left (u t))
  rw [N4_2.exp_eq_unit (hb t), Circle.exp_sub, h1, h2, ← Circle.exp_sub,
    N4_2.exp_eq_unit (N4_2.argOf_div (nv t) (nu t))]

end IGBlueprint.Lib.N27_1
