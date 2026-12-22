import IGBlueprint.Lib.N25_6InteriorAssembly
import IGBlueprint.Lib.N25_6DiskTest
import IGBlueprint.Lib.N25_6DiskKernelSurvival

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N25_6
open IGBlueprint

/-- The two original compact interior clauses follow without an
additional survival assumption, using the original strict disk kernel
and the full compact-exit conditional law. -/
theorem interior_complete {k : ℝ} (hk : 0<k) : InteriorTests k := by
  apply interior_of_disk
  · intro a b C J hJ o N he hu
    subst a
    exact diskTest_of_diskSurvival hk hu hJ
  · intro p hp hq L hL a ha
    exact legal_disk_kernel_survival hp.1 hL ha

end IGBlueprint.Lib.N25_6
