import IGBlueprint.StripFactor

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def coversGates {n : ℕ} (a : Fin n → ℝ) :=
  (∀ i, |a i| ≤ 40) ∧
  ∀ s : Side, ∀ h ∈ ({0,4,7,8,11,12,15,16} : Set ℝ), s.sign*h ∈ range a

end IGBlueprint
