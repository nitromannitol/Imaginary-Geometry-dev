import IGBlueprint.Lib.N68_2FinDefs
import IGBlueprint.Lib.N67_1FinOut
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N61_3FinPln

/-!
# Node 68.2: the step `PoleStep`

The radial path misses infinity (`N67_1Fin.lift_miss`, from 35.3), and the banks lie on its lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **The step.** -/
theorem poleStep : PoleStep := by
  intro h35 K w u hK hw hu
  filter_upwards [N67_1Fin.lift_miss h35 hK (N56_9Fin.twoEnded_of hw) hu] with g hg hS
  rintro ⟨x, hx, e⟩
  have hZ := hS.2.2.2.2
  refine hg x (N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hZ.1.1) hx) ?_
  show exchange (coverIn u x) = pt 0
  rw [e]
  exact N10_8Fin.exch_eq_zero.2 rfl

end IGBlueprint.Lib.N68_2Fin
