import IGBlueprint.Lib.N76_5Lengths
import IGBlueprint.Lib.N76_4BridgeReverse

/-! Fact `ExhaustingLoops` of 76.5 from the readings of the bead disks and of the wedge (stated in
76.3). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.N765

/-- The readings of the bead disks and of the wedge, as 76.3 states them. -/
def BeadReadings : Prop :=
  ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
    DiskReadings γ W ∧ ∀ M : Measure BeadSequence, quantumWedge γ W M → wedgeReadings γ M

/-- The shore lengths of a bead disk scale. -/
theorem wedge_diskLengths (h : BeadReadings) : WedgeDiskLengths :=
  wedge_diskLengths_of h

/-- The reversed bridge is a bridge. -/
theorem bridge_reversible (h : BeadReadings) : BridgeReverses := by
  intro γ W T ℓ hγ hW hT hℓ P q hP hq R hR
  exact IGBlueprint.Lib.N76_4Poisson.bridge_reverses γ W T ℓ (by linarith [hT.1])
    (by linarith [hℓ.1]) P q (h γ W hγ hW).1 hP hq R hR

theorem exhaustingLoops_of_readings
    (h : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
      DiskReadings γ W ∧ ∀ M : Measure BeadSequence, quantumWedge γ W M → wedgeReadings γ M) :
    ExhaustingLoops :=
  exhaustingLoops_of (bridgeLateOverlaps_of (wedgeEarlyOverlaps_of (wedge_diskLengths h))
    (bridge_reversible h))

end IGBlueprint.N765
