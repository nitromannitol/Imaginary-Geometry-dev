import IGBlueprint.S47TipsData
import IGBlueprint.HitPrograms
import IGBlueprint.Lib.N47_3Fin
import IGBlueprint.S35Targets
import IGBlueprint.S42First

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
  exact (Lib.N47_3Fin.n47_3_of n35_3 n42_2) D K w u E A hK hw hu hd hc he ha hp

end IGBlueprint
