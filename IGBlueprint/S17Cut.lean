import IGBlueprint.S17CutData
import IGBlueprint.Arms

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 17.1. The actual entry and exit points and the original connectors
are included. Independence is joint over both sides of the cut. -/
theorem n17_1 (K : ℝ) (hK : narrow K) :
    let P := stripCounter K
    ∃ F : Curve → Arms, HasLawOn P F (stripArms (dual K)) ∧
      Recovers P beforeZero (Prod.fst ∘ F) ∧
      (∀ᵐ c ∂P, critSplit c (F c)) ∧
      Given P (fun c => (beforeZero c,(F c).1)) afterZero (residual K ∘ Prod.snd) ∧
      Conditional P F id (fun a μ => independentPieces μ (pastGaps a ∪ actualFuture a)
        (fun C => inChart C.chart (critical K))) := by
  sorry

end IGBlueprint
