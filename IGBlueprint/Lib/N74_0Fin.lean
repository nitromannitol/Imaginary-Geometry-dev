import IGBlueprint.Lib.N74_0FinEnds
import IGBlueprint.Lib.N74_0FinConj
import IGBlueprint.Lib.N74_0FinMar

/-!
# Node 74.0: inversion and exchange of two ordinary whole-plane rays

`n74_0_of`: the statement (`Goal`, words of the node) from 77.0 (`Fibre`). Only the clauses 1 (uniqueness at fixed
ends) and 3 (the canonical pair has the ends `β`, `β`) of 77.0 are used, and only for the exchange identity. `marginals` and
`conjugation`: the two other clauses, without any hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N74_0Fin
open IGBlueprint
open IGBlueprint.Lib.N77_1Fin (Fibre fixedEnds')

/-- The first clause, without hypotheses. -/
theorem marginals (p : PairParameters) (hp : p.good) (β : ℝ) :
    Coupling (canonicalPair p β) (wpTrace p.q p.ρ (-β/Real.sqrt p.q)) (wpTrace p.q p.ρ (-β/Real.sqrt p.q)) := marginalStep p hp β

/-- The third clause, without hypotheses. -/
theorem conjugation (p : PairParameters) (hp : p.good) (β : ℝ) :
    (wpTrace p.q p.ρ (-β/Real.sqrt p.q)).map conjugateCurve = wpTrace p.q p.ρ (β/Real.sqrt p.q) := by
  rw [conjStep _ _ _ hp.1.1 hp.1.2 (N77_1Fin.good_nums hp).2,neg_div,neg_neg]

/-- The second clause at one `p` and `β`, from the two facts of 77.0 at the ends `β`, `β` that it needs. -/
theorem exchange (p : PairParameters) (hp : p.good) (β : ℝ) (h1 : ∀ P Q, fixedEnds' p (β,β) P → fixedEnds' p (β,β) Q → P = Q)
    (h3 : fixedEnds' p (β,β) (canonicalPair p β)) : (canonicalPair p β).map swapReversed = canonicalPair p β :=
  h1 _ _ (fixed_swap ends hp h3) h3

/-- **Node 74.0** from 77.0. -/
theorem n74_0_of (h : Fibre) : Goal := assembly h marginalStep ends conjStep

end IGBlueprint.Lib.N74_0Fin
