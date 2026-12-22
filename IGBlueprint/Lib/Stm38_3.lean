import IGBlueprint.S38CircleData

/-! The statement of node 38.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 38.3. -/
abbrev n38_3 : Prop :=
  ∀ (K ρ μ w : ℝ) (hK : 4 < K) (hr : crit K < ρ),
    ∀ᵐ r ∂OneRadial K ρ μ w fullTurn,
      let A := r.firstCircle true
      let B := r.firstCircle false
      (avoid K ≤ ρ → A = ∅) ∧
      (ρ < avoid K → dimH A = ENNReal.ofReal (forcedDim K ρ)) ∧
      (K < 8 → dimH B = ENNReal.ofReal (2-8/K)) ∧
      (8 ≤ K → hasArc B ∧ ∃ z ∈ B, 2 ≤ r.path.visits (pt z))

end IGBlueprint.Lib.Stm
