import IGBlueprint.Lib.N79_1FedRchTop
import IGBlueprint.Lib.N79_1FedRchOff

/-!
# `ReachStep` of node 79.1 from its two open parts

`reachStep_of_two : FieldStep → PockStep → ReachStep`. `OffStep` is proved in `N79_1FedRchOff`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1FedRch

theorem cornStep_of_pock (hP : PockStep) : CornStep := cornStep_of hP offStep

theorem reachStep_of_two (hF : FieldStep) (hP : PockStep) : IGBlueprint.Lib.N79_1Fed.ReachStep := reachStep_of_parts hF hP offStep

end IGBlueprint.Lib.N79_1FedRch
