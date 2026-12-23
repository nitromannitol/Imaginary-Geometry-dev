import IGBlueprint.Lib.N79_1RulPstCnd
import IGBlueprint.Lib.N79_1RulPstMov

/-!
# Step 1b of 79.1, `PastRun`: the assembly

`PairLocStep` and `CondStep` are proved (`pairLocStep_of`, `condStep`). `pastRun_of_three` has the three parts which are proved elsewhere as hypotheses;
`clockStep` and `moverStep` are proved, so `ValueStep` is the only part which is left (`pastRun_of_value`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint.Lib.N79_1RulWst

/-- **`PastRun`** from the measurable line, the clock and the values. -/
theorem pastRun_of_three (hM : MoverStep) (hC : ClockStep) (hV : ValueStep) : PastRun :=
  pastRun_of hM hC (pairLocStep_of hM) hV condStep

/-- **`PastRun`** from the values. -/
theorem pastRun_of_value (hV : ValueStep) : PastRun := pastRun_of_three moverStep clockStep hV

end IGBlueprint.Lib.N79_1RulPst
