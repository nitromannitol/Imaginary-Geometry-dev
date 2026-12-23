import IGBlueprint.Lib.N35_3FinChdAsm
import IGBlueprint.Lib.N35_3FinChdFol
import IGBlueprint.Lib.N35_3FinChdLau

/-!
# Node 35.3: the cap piece for the chordal graph

The chordal branch is compared with the radial branches to far interior targets. The launch comparison `chordLaunch35`
has no hypothesis. The comparison of two radial branches is a hypothesis here: `DiskDisk35`, or the one step `Step35` from
which it follows. So node 35.3 follows from `Step35` alone.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N35_3

/-- The cap piece for the chordal graph, from the comparison of two radial branches. -/
theorem chordCapFollow35_of_disks (hdd : DiskDisk35) : ChordCapFollow35 :=
  chordCapFollow35_of_pieces chordLaunch35 (diskFollow35_of hdd)

/-- The same from the cap piece for two interior targets. -/
theorem chordCapFollow35_of_caps (h : CapFollow35) : ChordCapFollow35 :=
  chordCapFollow35_of_disks (diskDisk35_of h)

/-- The same from one short step for two interior targets. -/
theorem chordCapFollow35_of_step (h : Step35) : ChordCapFollow35 :=
  chordCapFollow35_of_caps (capFollow35_of cutOrder35 h)

/-- **Node 35.3**, from one short step for two interior targets. -/
theorem n35_3_of_step (h : Step35) : Stm.n35_3 :=
  n35_3_of h (chordCapFollow35_of_step h)

end IGBlueprint.Lib.N35_3
