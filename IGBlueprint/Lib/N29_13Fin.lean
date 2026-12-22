import IGBlueprint.Lib.Stm29_13
import IGBlueprint.Lib.N29_13FinCnt
import IGBlueprint.Lib.N29_13FinLps
import IGBlueprint.Lib.N29_13FinSlf
import IGBlueprint.Lib.N29_13FinCar
import IGBlueprint.Lib.N29_13FinPas

/-!
# Node 29.13: the uniform finite bound for the self crossings

`n29_13` has exactly the frozen type.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N29_13Fin

/-- **Node 29.13.** -/
theorem n29_13 : IGBlueprint.Lib.Stm.n29_13 :=
  n29_13_of_steps (fun _ hk hG _ _ _ φ w hp hw hF hΦ hS => ⟨lineStep hk hG φ hw hp hF hΦ hS,
    selfStep hk hG φ w hp hF hΦ hS, loopStep hk hG φ w hp hF hS, unbStep hk hG φ w hp hF,
    carryStep hk hG φ w hp hF⟩) countStep

end IGBlueprint.Lib.N29_13Fin
