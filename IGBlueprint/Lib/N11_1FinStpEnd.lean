import IGBlueprint.Lib.N11_1FinStpAsm
import IGBlueprint.Lib.N11_1FinStpTie
import IGBlueprint.Lib.N11_1FinStpMar
import IGBlueprint.Lib.N11_1FinStpCov
import IGBlueprint.Lib.N11_1FinStpFib

/-! # Node 11.1, `Step`: the assembly with the parts (B)-(F)

Only the part (A), `Landing`, is left as an argument. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_1FinStpEnd

open IGBlueprint.Lib.N11_1FinStpDefs

theorem step_of_landing (hL : Landing) : IGBlueprint.Lib.N11_1FinDefs.Step :=
  N11_1FinStpAsm.step_of hL N11_1FinStpLeg.again N11_1FinStpLeg.tied N11_1FinStpMar.markov
    N11_1FinStpDefs.coverMeas N11_1FinStpDefs.fibres

end IGBlueprint.Lib.N11_1FinStpEnd
