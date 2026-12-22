import IGBlueprint.S47TipsData
import IGBlueprint.HitPrograms

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 47.3. E is arbitrary in addition to the countable family
supplying radial comparisons. No radial prefix is required for
agreement of the continuations. -/
theorem n47_3 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (E : Set Candidate)
    (A : Set HitProgram) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H)
    (hd : D.forProfile w u) (hc : E.Countable) (he : ∀ d ∈ E, d.valid K w)
    (ha : A.Countable) (hp : ∀ p ∈ A, p.offered D) :
    comparisons K w u (radialComparisons K w u) ∧ tippedWords D K w u E A := by
  sorry

end IGBlueprint
