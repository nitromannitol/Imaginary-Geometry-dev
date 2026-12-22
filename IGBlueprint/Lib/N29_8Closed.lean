import IGBlueprint.Lib.Stm29_8
import IGBlueprint.Lib.N29_8FinAsm
import IGBlueprint.Lib.N29_8Plane
import IGBlueprint.Lib.N29_8Prop
import IGBlueprint.Lib.N29_5Closed

/-!
# Node 29.8 from the frozen nodes 27.5 and 28.2

`n29_8_of`: the assembly `n29_8_from` with node 29.5, the graph statement in the plane (`plane_graphs_all`)
and in proper domains (`proper_graphs`) put in.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_8Closed

/-- **Node 29.8** from nodes 27.5 and 28.2. -/
theorem n29_8_of (h275 : type_of% @IGBlueprint.n27_5) (h282 : type_of% @IGBlueprint.n28_2) :
    IGBlueprint.Lib.Stm.n29_8 :=
  have hP : N29_8Fin.PlaneGraphs := N29_8Plane.plane_graphs_all @h275 h282
  N29_8Fin.n29_8_from (N29_5Closed.n29_5_of @h275 h282) hP (N29_8Prop.proper_graphs @h275 h282 hP)

end IGBlueprint.Lib.N29_8Closed
