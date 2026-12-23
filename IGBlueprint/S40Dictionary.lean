import IGBlueprint.Switches
import IGBlueprint.Lib.N40_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 40.1. Work on the conditional fiber after fixing any common past.
The old chart can have several accesses to the same physical point. -/
theorem n40_1 (k x α : ℝ) (b : Steps) (C : Set (List Switch))
    (A : Set ℝ) (D : ChordDictionary) (hk : flowing k) (hb : b.valid)
    (hc : C.Countable) (ha : A.Countable) (hw : A ⊆ Ioo α (α+π))
    (hs : ∀ p ∈ C, p ≠ [] ∧ ∀ i ∈ p, i.1 ∈ A ∧ OwnTest.valid i.2)
    (hd : D.valid A)
    (hr : ∀ᵐ h ∂b.law,
      let c := SwitchState.start k b x h
      D.dense c k A ∧ ∀ p ∈ C, c.interior k p ∧ c.protects k p) :
    ∀ᵐ h ∂b.law,
      let c := SwitchState.start k b x h
      let Y := ordinaryRanges c k C
      let Z := ordinaryRanges c k (D.programs A)
      Y ⊆ Z ∧ ∀ (old : Region) (f : SphereMap), ContinuousOn f (closure half) →
                    closure (old ∪ f '' Y) ⊆ closure (old ∪ f '' Z) := by
  exact Lib.N40_1Fin.n40_1 k x α b C A D hk hb hc ha hw hs hd hr

end IGBlueprint
