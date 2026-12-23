import IGBlueprint.S77Support
import IGBlueprint.Lib.N77_4Node

/-! Node 78.1, positive trials: the cell of node 77.4 with its pockets. From two stubs whose fillings are disjoint one
obtains a ribbon pair by deforming a pair of model crossings; the event that the two paths run in the two ribbons, and
that the second path stays in the inner filling up to its last visit of the entry and in the outer filling after its
first visit of the exit, has positive probability. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem cell_positive (p : PairParameters) (hp : p.good) :
    ∀ μ : Measure DirectedPair, IsProbabilityMeasure μ → ∀ (A D : Curve) (j : ℤ),
      Disjoint (innerFill A) (outerFill D) → (∀ᵐ x ∂μ, keepsStubs A D j x) → pairSupport μ A D j p →
      ∃ B C : Ribbon, ribbonPair B C A D j ∧
        Positive μ {x | inStubRibbons B C x ∧
          (x.2.part 0 (x.2.lastTime C.entry)).trace ⊆ innerFill A ∧
          (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ outerFill D} := by
  sorry

end IGBlueprint.E3
