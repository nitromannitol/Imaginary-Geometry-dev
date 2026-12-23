import IGBlueprint.Lib.N81_2FinRoot
import IGBlueprint.Lib.N78_Ends

/-!
# Node 81.2, `EndsAe` from 77.2

`endsAe`: at levels `≤ -2` with single tips the two deep stubs end in single tips and are in order, almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root812

attribute [-instance] curveTopology

/-- The geometry of 77.2 for the first path and for its reversal. -/
theorem geometry_ae (h772 : T77_2) (p : PairParameters) (hp : p.good) (P : Measure DirectedPair) (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
  have h0 : ∀ᵐ x ∂P, stubGeometry x.1 ∧ stubGeometry x.2 := (h772 p P hp hP false).1
  have h1 : ∀ᵐ x ∂P.map directedReverse, stubGeometry x.1 ∧ stubGeometry x.2 := (h772 p P hp hP true).1
  filter_upwards [hP.2.1, h0, ae_of_ae_map measurable_directedReverse.aemeasurable h1] with x a b c using ⟨a.1, b.1, c.1⟩

theorem endsAe (h772 : T77_2) : EndsAe := by
  intro p P hp hP u hu s t hs ht
  filter_upwards [geometry_ae h772 p hp P hP, hu] with x a b
  exact ⟨(b s).1, (b t).2, IGBlueprint.Lib.N78_Ends.capTime_lt_outerAt a.1 a.2.1 a.2.2 hs ht⟩

end IGBlueprint.Root812

#print axioms IGBlueprint.Root812.endsAe
