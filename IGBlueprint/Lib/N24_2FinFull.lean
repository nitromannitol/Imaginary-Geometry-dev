import IGBlueprint.Lib.N24_2Fin
import IGBlueprint.Lib.N24_1Fin

/-!
# Node 24.2 without hypotheses

The conditional theorem `n24_2_of` with node 24.1 filled in by `N24_1Fin.n24_1_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint

/-- **Node 24.2.** -/
theorem n24_2 (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a :=
  n24_2_of N24_1Fin.n24_1_of q b C a hq ha J hJ

end IGBlueprint.Lib.N24_2Fin
