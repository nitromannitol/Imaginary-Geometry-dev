import IGBlueprint.Lib.N77_4First
import IGBlueprint.Lib.N77_4Second

/-!
# Node 77.4

The words of `n77_4` in the text of `S77Support` which is not yet on main: the first situation is
`N77_4First.first_half`, the second `N77_4Second.second_half`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_4Node
open IGBlueprint IGBlueprint.AnnularCut

theorem n77_4 :
    (∀ (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters), p.good → IsProbabilityMeasure P →
      Disjoint (innerFill A) (outerFill D) → (∀ᵐ x ∂P, keepsStubs A D j x) → pairSupport P A D j p →
      (∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
        ∀ B C, ribbonPair B C A D j → Positive P {x | inStubRibbons B C x}) ∧
    (∀ (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve), IsProbabilityMeasure P →
      I.marked → I.separated → (∀ s, IsPreconnected (I.receive s)) → (∀ᵐ x ∂P, I.crossing x) → matchSupport P I M →
      (∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
        ∀ B C, matchPair I B C → Positive P {x | lands I B false x.1 ∧ lands I C true x.2}) := by
  exact ⟨fun P A D j p hp hP hdis hk hs => IGBlueprint.Lib.N77_4First.first_half P A D j p hp hP hdis hk hs,
    fun P I M hP hI hs hr hk hM => IGBlueprint.Lib.N77_4Second.second_half P I M hP hI hs hr hk hM⟩

end IGBlueprint.Lib.N77_4Node
