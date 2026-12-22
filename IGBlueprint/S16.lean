import IGBlueprint.Derivatives
import IGBlueprint.Lib.N16_2
import IGBlueprint.Lib.N16_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 16.1. Rule out every deterministic finite placement and list,
including lists with possible threshold. The chart exchange is -1/z. -/
theorem n16_1 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b)
    (h : min a b < crit K) :
    ∀ w : Word, w.ordered → reverseLaw (adjLaw K a b) ≠ chordal K w := by
  exact Lib.N16_1Fin.n16_1 K a b hK ha hb h

/-- 16.2. The obstruction holds also in the anticonformal convention. -/
theorem n16_2 :
    -2 < (-3/2 : ℝ) ∧ (-3/2 : ℝ) < crit 6 ∧ crit 6 = -1 ∧
    ∀ w : Word, w.ordered →
      reverseLaw (adjLaw 6 (-3/2) 0) ≠ chordal 6 w ∧
      inChart antiExchange ((adjLaw 6 (-3/2) 0).map Curve.rev) ≠ chordal 6 w := by
  refine ⟨by norm_num, by norm_num [crit], by norm_num [crit], fun w hw => ⟨?_, ?_⟩⟩
  · exact n16_1 6 (-3/2) 0 (by norm_num [narrow]) (by norm_num) (by norm_num)
      (by rw [min_eq_left (by norm_num)]; norm_num [crit]) w hw
  · rw [Lib.N16_2.antiExchange_eq (by norm_num) (-3/2) 0]
    exact n16_1 6 0 (-3/2) (by norm_num [narrow]) (by norm_num) (by norm_num)
      (by rw [min_eq_right (by norm_num)]; norm_num [crit]) w hw

end IGBlueprint
