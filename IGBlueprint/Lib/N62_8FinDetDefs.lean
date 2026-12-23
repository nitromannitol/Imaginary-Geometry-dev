import IGBlueprint.Lib.N62_8FinDefsB

/-!
# Node 62.8: `MergeStepB` away from the marks of the word

`MergeStepC` is `MergeStepB` with one more hypothesis, `x₀ ∉ w.marks`. A word may have marks of weight zero inside an interval of
constant weight, and `Stage.landingEnd` excludes all marks, so `StageGood.landing` says nothing about a landing at such a mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

/-- **Step 6, with the contact off the marks.** -/
def MergeStepC (k : ℝ) : Prop :=
  ∀ {U O : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage), Rigid k S → (∀ p ∈ S, Reads k p.1 p.2.2) → StageGood k S w X g →
    Picture k θ h w X g d q A C t x₀ s' t' → x₀ ∉ w.marks → -2 < q → O ≤ U → A.pos s' ∈ points O →
    (∃ D, A.signed C k s' t' d.s.opp D) →
    (∀ V ≤ O, A.clearSide s' d.s.opp V → ∃ R : RecordCap, R.incident V A C s' t' d.s.opp ∧ Lands R A C ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q)) →
    ∃ r ∈ Ioo t 1, ∃ σ, σ t = t' ∧ Carried d X.path C t r σ

end IGBlueprint.Lib.N62_8Fin
