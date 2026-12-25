import MoT.SrfLaws

/-!
# B2, words: the excursion and the excursion measure `n_{v,c}` by its maximum (text §4.2, `eq:excursion`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace MoT.S04B2

/-- The excursion with maximum `m = q.2`, maximum at time zero: `m - R^{v,c}` on both sides. -/
def exc (v c : ℝ) (q : TwoSided × ℝ) (x : ℝ) : ℝ := q.2 + hat v c q.1 x

/-- The excursion measure `n_{v,c}` with its data: the Brownian motions of the two halves, and the maximum with density `(2c/v) e^{-2cm/v} dm`. -/
def excM (v c : ℝ) : Measure (TwoSided × ℝ) := twoSided.prod (maxInt v c)

/-- Exchange of the two halves. -/
def swapHalves (q : TwoSided × ℝ) : TwoSided × ℝ := ((q.1.1, q.1.2.2, q.1.2.1), q.2)

end MoT.S04B2
