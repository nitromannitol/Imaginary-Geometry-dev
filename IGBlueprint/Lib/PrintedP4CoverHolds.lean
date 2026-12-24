import IGBlueprint.Lib.P4K3Cover
import IGBlueprint.Lib.PrintedP4CoverDefs

/-! IG IV, P4: the covering of a boundary line by rays from a dense start holds. -/

set_option autoImplicit false

namespace IGBlueprint.PrintedIV

/-- `CoverShared`, which Theorems 1.8 and 1.9 took as a premise. -/
theorem coverShared_holds : CoverShared := fun k x θ b z hk hb hr hz =>
  IGBlueprint.Lib.P4K3.cover_shared k x θ b z hk hb hr hz

end IGBlueprint.PrintedIV
