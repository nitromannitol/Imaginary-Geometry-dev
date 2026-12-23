import IGBlueprint.Lib.N77_2FinPth

/-! The first clause of the statement, for the pair itself. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

/-- Both lines of an ordered pair have the stub geometry. -/
theorem stub_of_ordered {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : stubGeometry' x.1 ∧ stubGeometry' x.2 := by
  obtain ⟨h1,h2⟩ := cuts_of_ordered h
  obtain ⟨e,-,he,-,-,hA⟩ := stub_of_lift h1 h.1
  obtain ⟨e',-,he',-,-,hB⟩ := stub_of_lift h2 h.2.1
  exact ⟨he.stub hA,he'.stub hB⟩

/-- Under the component law the first path has an ordered partner. -/
theorem partner {p : PairParameters} {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (h : pairComponents' p A M) :
    ∃ B, orderedLifts (heldLift' A) (relativeLift (heldLift' A) B) (A,B) := by
  obtain ⟨B,hB,-⟩ := h.2.2.2.exists
  exact ⟨B,hB⟩

theorem ae_ordered {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → Curve} {p : PairParameters}
    (h : Conditional P F G (pairComponents' p)) : ∀ᵐ x ∂P, ∃ B, orderedLifts (heldLift' (F x)) (relativeLift (heldLift' (F x)) B) (F x,B) := by
  obtain ⟨K,hK,h1⟩ := h
  refine ae_of_ae_map (p := fun A => ∃ B, orderedLifts (heldLift' A) (relativeLift (heldLift' A) B) (A,B)) hK.1 ?_
  filter_upwards [h1,hK.2.2.2.1] with A hA hM
  exact partner hA

/-- **The first clause.** -/
theorem stub_ae {p : PairParameters} {P : Measure DirectedPair} (h : OrderedResampling' p P) :
    ∀ᵐ x ∂P, stubGeometry' x.1 ∧ stubGeometry' x.2 := by
  filter_upwards [ae_ordered h.2.2.1,ae_ordered h.2.2.2] with x ⟨B,hB⟩ ⟨C,hC⟩
  exact ⟨(stub_of_ordered hB).1,(stub_of_ordered hC).1⟩

end IGBlueprint.Lib.N77_2Fin
