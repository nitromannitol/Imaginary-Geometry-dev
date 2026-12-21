import IGBlueprint.S22
import IGBlueprint.Lib.N24_3CoordinateData
import IGBlueprint.Lib.N24_3ActualPair

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 24.3. Includes absolute marked-law correspondence and the
disintegration by just the quotient on a local neighborhood. -/
theorem n24_3 (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ) (hk : flowing k)
    (hc : c.good) (hm : properData c.U m) :
    ∀ B, exitWindow B c.U → c.pair k m B ∧
      ∀ O, exitWindow O c.U → insideCompactly B O → c.localKernel k m B O := by
  exact Lib.N24_3.actual_24_3_of_unique hc hk hm
    (fun U n hn V hV=>((n22_1 (Seed.flow k 0 0) U n (Lib.PlaneTurn.flow_good hk) hn).1 V hV).1)

end IGBlueprint
