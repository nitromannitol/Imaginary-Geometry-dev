import IGBlueprint.Lib.N11_4TrimNearSideJoin
import IGBlueprint.Lib.N11_4TrimSideNear

/-!
# Node 11.4: the near side of the alternative chord

`trimNearSideStep_of_near` applied to `side_near_of_chain`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- **The near side of the alternative chord**, for every shape. -/
theorem trimNearSideStep (κ : Shape) : TrimNearSideStep κ :=
  trimNearSideStep_of_near κ side_near_of_chain

end IGBlueprint.Lib.N11_4
