import MoT.Sk06Def

/-!
# Statements of Section 6, fourth file: one completion for all levels, the labels, the clock (09-marks 280 to 335; and P9)

`c = -wedgeDrift γ w = γ/2 - w/γ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk06

open Anc6

instance (γ c r : ℝ) : IsProbabilityMeasure (hitLaw γ c r) := by unfold hitLaw; infer_instance

end MoT.Sk06
