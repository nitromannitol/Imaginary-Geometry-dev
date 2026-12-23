import IGBlueprint.Lib.N79_1FedRchEnd
import IGBlueprint.Lib.N79_1FedRchPkt

/-!
# `ReachStep` of node 79.1 from `FieldStep`

`PockStep` is proved in `N79_1FedRchPkt`, `OffStep` in `N79_1FedRchOff`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1FedRch

theorem cornStep : CornStep := cornStep_of_pock pockStep

theorem reachStep_of_field (hF : FieldStep) : IGBlueprint.Lib.N79_1Fed.ReachStep := reachStep_of_two hF pockStep

end IGBlueprint.Lib.N79_1FedRch
