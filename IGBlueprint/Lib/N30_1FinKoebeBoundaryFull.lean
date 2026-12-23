import IGBlueprint.Lib.N30_1FinKoebeBoundary
import IGBlueprint.Lib.N30_1FinKoebeReflect

/-! # `GoalBoundary` of node 30.1 without hypotheses -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- **Boundary extension** of a conformal map from a circular domain onto a bounded domain. -/
theorem goalBoundary_full : GoalBoundary := goalBoundary goalReflect

end IGBlueprint.Lib.N30_1FinKoebe
