import IGBlueprint.Lib.N76_5FarAsm
import IGBlueprint.Lib.N76_5FarBound
import IGBlueprint.Lib.N76_5FarClock
import IGBlueprint.Lib.N76_5FarRefProof

/-!
# Lemma 76.5: the bound in the far field

The only premise is `DiskReadings`, which the root of 76.5 proves from 76.3.
-/

open Set

namespace IGBlueprint.N765

/-- `FarFieldBound`, given the readings of a quantum disk. -/
theorem farFieldBound_of_disk
    (hdisk : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ ^ 2 / 2) → DiskReadings γ W) :
    FarFieldBound :=
  farFieldBound_of far_clock farBound_proof far_ref hdisk

end IGBlueprint.N765
