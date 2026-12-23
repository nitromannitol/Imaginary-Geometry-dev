import IGBlueprint.Lib.N46_2FinAsm
import IGBlueprint.Lib.N46_2FinMea
import IGBlueprint.Lib.N46_2FinRcB
import IGBlueprint.Lib.N46_2FinDsk

/-!
# Node 46.2: conditional field at visits selected by two marked rays

The frozen statement is false as typed (`Lib/DefectA03Test.lean`, `n46_2_no_instance`). `n46_2_corrected_of`: the statement with the
remainder read up to null sets and the outside field in the pin outside. `n46_2_versioned_of`: the same with the frozen `ProjectionTest`
for a measurable version of the field, as the other group repaired 34.2. The hypothesis `Split` is
`IGBlueprint.Lib.N33_2.MarkedSplit`'s repository, which is proved there.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N46_2Fin

theorem n46_2_corrected_of (hs : Split) : Corrected :=
  corrected_of areaStep sightStep testStep (meanStep_of hs) recordStep carryStep diskStep

theorem n46_2_versioned_of (hs : Split) : Versioned := versioned_of_corrected (n46_2_corrected_of hs)

end IGBlueprint.Lib.N46_2Fin
