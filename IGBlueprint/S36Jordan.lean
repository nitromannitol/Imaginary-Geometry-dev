import IGBlueprint.S36JordanData
import IGBlueprint.JordanOrder
import IGBlueprint.Lib.N36_2FinEnd
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 36.2. The graph has no wall or dense-family input. Its field
is absolute with signed heights −λ',+λ' before the chart change. -/
theorem n36_2 (K : ℝ) (hK : 4 < K) :
    intrinsicPlain K (plainFill K) ∧
    (∀ G, intrinsicPlain K G → G =ᵐ[Word.bare.field K] plainFill K) ∧
    (∀ (U : Window) (x y : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
      StripChart f (onSphere U) x y → physicalFilling K .bare (plainFill K) f U) ∧
    (8 ≤ K → wideBlocks K) := by
  exact (Lib.N36_2Fin.n36_2_end n34_2 n34_3 n34_4 n35_3) K hK

end IGBlueprint
