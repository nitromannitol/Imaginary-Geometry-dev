import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N25_2GffLaw

/-!
# Node 79.1, step 1b: `GaussStep`

The window of a marked cut is Greenian and the mean is harmonic there (`N79_1PosStaCut`), so the law of the field is a probability law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

theorem gaussStep : GaussStep := fun p _ _ hI =>
  N25_2.isProbabilityMeasure_gffLaw (N79_1PosSta.greenian_window hI).2
    ((N79_1PosSta.harmonic_mean p hI).continuousOn.locallyIntegrableOn (isOpen_interior.measurableSet))

end IGBlueprint.Lib.N79_1Rul
