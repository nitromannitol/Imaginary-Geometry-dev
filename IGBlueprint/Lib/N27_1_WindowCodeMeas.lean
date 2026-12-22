import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N27_1Decoder

/-! 27.1: the window code is measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

abbrev ViewSpace (U : ℕ → Window) := ∀ n, Fld (U n)
def windowCode (U : ℕ → Window) (V : Window) (T : Fld V) : ViewSpace U :=
  fun n => if U n ≤ V then restrictField (U n) T else 0

theorem WindowCodeMeas (U : ℕ → Window) (V : Window) :
    Measurable (windowCode U V) := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : U n ≤ V
  · simp only [windowCode, if_pos h]
    exact N2_3R.measurable_restrictField h
  · simp only [windowCode, if_neg h]
    exact measurable_const

end IGBlueprint.Lib.N27_1
