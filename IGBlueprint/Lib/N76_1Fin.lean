import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinAreaEnd
import IGBlueprint.Lib.N76_1FinLineEnd

/-!
# Node 76.1: local quantum area and boundary length

`n76_1`: the assembly.

* step 1 (`step_chart`): the readings are uniformly controlled on the classes of holomorphic circles;
* steps 2, 3 (`step_read`, `step_linear`): circle readings of a pull-back, comparison with round circles;
* steps 4, 5 (`step_area_window`, `step_line_window`): the window property of the Dirichlet field, from the
  free field on the half-plane;
* steps 6, 7 (`step_area_end`, `step_line_end`): the limits and their coordinate change.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N76_1Fin

/-- **Node 76.1.** -/
theorem n76_1 : Statement :=
  statement_of_steps step_chart step_area_window step_line_window step_area_end step_line_end

end IGBlueprint.Lib.N76_1Fin
