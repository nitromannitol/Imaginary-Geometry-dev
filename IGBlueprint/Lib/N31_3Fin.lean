import IGBlueprint.Lib.N31_3FinDiscs
import IGBlueprint.Lib.N31_3FinTS
import IGBlueprint.Lib.N31_3FinEG
import IGBlueprint.Lib.N31_3FinOS

/-!
# Node 31.3: additional seeds and local field differences

The frozen statement, with no hypotheses. The steps are in `N31_3FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint

theorem traceShiftProper : TraceShiftProper := traceShiftProper_of traceShift

theorem determination : Determination := determination_of traceShiftProper exitFromGeometry

theorem sameIndex : SameIndex := sameIndex_of oneSeed

theorem discHeights : DiscHeights := discHeights_of oneSeed sameIndex

/-- **Node 31.3.** The first family determines every additional family of rays; when the additional seeds are the dyadic points and
the first families agree, two samples have fields which differ on every disc by the period times the common difference of the
integers of the seeds in this disc. -/
theorem n31_3 {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a : TreeSample U Ω) (ha : a.valid P m k θ z w) :
    Recovers P (a.observedAt z) (a.additional w) ∧
    (range w = dyadicSeeds U → ∀ b : TreeSample U Ω, b.valid P m k θ z w →
      a.observedAt z =ᵐ[P] b.observedAt z → ∀ᵐ x ∂P, a.heightTest b w k x) :=
  n31_3_of_steps determination discHeights P m k θ z w a ha

end IGBlueprint.Lib.N31_3Fin
