import IGBlueprint.S64TurnData
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N64_1Fin
import IGBlueprint.Lib.N64_3Fin
import IGBlueprint.S57Rooted
import IGBlueprint.S60Shore

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.1. Translation by +1 in ℓ takes the older visit at −1
to the terminal one. The sign remains significant at K = 6. -/
theorem n64_1 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).turned := by
  exact (Lib.N64_1Fin.n64_1_of n35_3) K w u hK hw hu

/-- 64.3. The compact prefix in the parent includes the point
of landing. The list of targets and the angle are prescribed. -/
theorem n64_3 (K : ℝ) (w : Word) (z : SeedList) (θ : ℝ)
    (hK : narrow K) (hw : w.branching K) (hz : range z ⊆ H) (ht : θ ∈ strictAngles) :
    ∀ᵐ g ∂w.field K, ∀ i,
      let d := fusedAt K w g (z i)
      d.firstLanding θ ∧ ∀ s : Side, d.firstLanding (s.θ+π) := by
  exact (Lib.N64_3Fin.n64_3_of n25_6 n35_3 n60_1 n57_2) K w z θ hK hw hz ht

end IGBlueprint
