import IGBlueprint.Lib.P17ManyRoot
import IGBlueprint.Lib.P17ManyEstimate

/-!
# The boundary point with many force points: no accumulation

The estimate for the driving process with many force points, put into the reduction of the statement on accumulation to that estimate.
-/

namespace IGBlueprint.Lib.BoundaryPoint.Many

/-- The statement `NoAccumulationManyStmt` on many force points holds, with no further premise. -/
theorem noAccumulationMany : NoAccumulationManyStmt :=
  noAccumulationMany_of_estimate manyEstimate

end IGBlueprint.Lib.BoundaryPoint.Many
