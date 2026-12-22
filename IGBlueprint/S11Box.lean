import IGBlueprint.S11BoxData
import IGBlueprint.BoxData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 11.3. In arrival the local replacement is the finite word in the
flank-cut domain. In departure the same base law works for all inputs.
Local data include the actual exterior and the chosen terminal cap.
The local comparison regions are shared before any central variation. -/
theorem n11_3 (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      F.arrivals k r N B δ H p M ∧ F.departures k r N B δ H p M := by
  sorry

end IGBlueprint
