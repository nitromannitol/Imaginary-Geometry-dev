import IGBlueprint.Lib.N78_MhgAna
import IGBlueprint.Lib.N78_MhgBwd

/-!
# Node 78.1: the graph of the flow law is the projection of a Borel set

`flowGraph_analytic`, word for word as in `MeansFlowRoot.lean`. The clause `FlowPart` holds exactly when the law has codes (`fwd`, `bwd`), and the
clauses on the codes form a projection of a Borel set (`main_ana`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters)

theorem flowGraph_analytic (hp : p.good) (second : Bool) :
    ∃ T : Set (((AnnularCut × Curve) × ProbabilityMeasure Curve) × ℝ), MeasurableSet T ∧
      ∀ (w : AnnularCut × Curve) (ν : ProbabilityMeasure Curve), (∃ r, ((w, ν), r) ∈ T) ↔
        w.1.marked ∧ HeldPath w.1 w.2 second ∧ FlowPart w.1 p w.2 second (ν : Measure Curve) := by
  obtain ⟨B, hB, h⟩ := (Lib.N78_Mhg.main_ana hp second).real
  refine ⟨{z | B z}, measurableSet_setOfPred.2 hB, fun w ν => ?_⟩
  have hν : IsProbabilityMeasure (ν : Measure Curve) := inferInstance
  refine (h (w, ν)).symm.trans ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨b, l, k⟩, h3, h4⟩
    exact ⟨h1, h2, Lib.N78_Mhg.bwd hp h1 h2 h3 h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, Lib.N78_Mhg.fwd hp h1 h2 h3⟩

end IGBlueprint.E3
