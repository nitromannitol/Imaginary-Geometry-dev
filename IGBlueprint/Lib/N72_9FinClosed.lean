import IGBlueprint.Lib.N72_9Fin
import IGBlueprint.Lib.N72_9FinCov
import IGBlueprint.Lib.N72_9FinSwp
import IGBlueprint.Lib.N72_9FinTch
import IGBlueprint.Lib.N72_9FinHitEnd
import IGBlueprint.Lib.N72_9FinArc

/-!
# Node 72.9 from 72.1, 72.7 and 72.8
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_9Fin

/-- **72.9.** -/
theorem n72_9_top : Stm72_9 :=
  n72_9_of_steps (N72_9FinCov.coverStep_of N72_9FinSwp.sweepStep N72_9FinTch.touchStep @IGBlueprint.n72_7) N72_9FinHit.hitStep N72_9FinArc.arcStep
    @IGBlueprint.n72_1 @IGBlueprint.n72_8

end IGBlueprint.Lib.N72_9Fin
