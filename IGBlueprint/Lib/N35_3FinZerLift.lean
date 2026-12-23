import IGBlueprint.Lib.N35_3FinZer
import IGBlueprint.Lib.N35_3FinStpLaw

/-!
# Node 35.3: two branches near the start, for the word moved by an automorphism of the disk

`zeroLift35`: the statement `ZeroLift35`, from `zero35Fifty` and `partner_pull35`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- **Two branches of one field, seen from `0` and from `mob35 θ c 0`, agree near the start.** -/
theorem zeroLift35 : ZeroLift35 := by
  intro K hK a C θ c hc ha hat F hF
  have hK0 : 0 < K := by linarith
  filter_upwards [zero35Fifty K hK a C (pull35 θ c a) C (mob35 θ c) (marg35 θ c) ha hat
    (strength_zero35 hK0 hat) (partner_pull35 hK0 hc ha hat C) F hF] with x hx r' q hq
  refine hx q ?_
  rw [show mob35 θ c 0 = N35_3Zer.aut θ c 0 from rfl, N35_3Zer.norm_aut_zero]
  exact hq

end IGBlueprint.Lib.N35_3
