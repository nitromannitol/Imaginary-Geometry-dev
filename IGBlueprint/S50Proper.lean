import IGBlueprint.S50ProperData
import IGBlueprint.Lib.N49_5Fin
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N50_1Fin
import IGBlueprint.Lib.N50_2Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S66Proper

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 50.1. The critical word is used even on the components
that carry an interval of the original boundary. -/
theorem n50_1 (K : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    lowerProper K (criticalPair K) u ∧ criticalProduct K (criticalPair K) u := by
  exact (Lib.N50_1Fin.n50_1_of n66_3) K u hK hu

/-- 50.2. The initial intersection is a host for its chord,
with its own two original intervals on each bank. -/
theorem n50_2 (K : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    earlyBanks K .bare u ∧ sampledHosts K ∧
    (∀ᵐ g ∂Word.bare.field K, ∃ B : IntersectionHost, B.actual K u g) := by
  exact (Lib.N50_2Fin.n50_2_of n34_2 n34_3 n34_4 n35_3) K u hK hu

/-- 49.5. Both completions have the same marked continuation
after a merger, in arbitrarily small neighborhoods of the target. -/
theorem n49_5 (K : ℝ) (w : Word) (z : SeedList) (u : ℂ)
    (hK : narrow K) (hw : w = .bare ∨ w = criticalPair K)
    (hz : inHalf z) (hu : u ∈ H)
    (A : HField → BankPair) (hBanks : ∀ i, earlyBanks K w (z i))
    (hTail : (u ∈ range z ∧ readsArms K w u A) ∨ sameReturnTails K w z u A) :
    earlyBanks K w u ∧ readsArms K w u A := by
  exact (Lib.N49_5Fin.n49_5_of n35_3) K w z u hK hw hz hu A hBanks hTail

end IGBlueprint
