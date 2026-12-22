import IGBlueprint.Lib.N10_3FinC2

/-!
# Node 10.3: uniform tightness in a fixed strip

`n10_3`: the frozen statement, with no hypotheses, from `clause_one` and `clause_two`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint

/-- **Node 10.3.** Position uniformity, including an omitted mark. -/
theorem n10_3 (k l r : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (ε : ℝ) (he : 0 < ε) :
    (∃ K, compactCurves K ∧ (∀ c ∈ K, halfChord c ∧ c.Simple) ∧
      ∀ w : Word, w.single l r → (chordal k w).real Kᶜ < ε) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ (w : Word) (s : Side) (h : ℝ),
      w.single l r → w.protects k s → (chordal k w).real (nearUnit s h δ) < ε) :=
  ⟨clause_one hk hl hr he, clause_two hk hl hr he⟩

end IGBlueprint.Lib.N10_3Fin
