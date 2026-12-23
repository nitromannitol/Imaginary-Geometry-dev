import IGBlueprint.S79GaussianData


section StepsForGroupL

set_option autoImplicit false
noncomputable section Nc_Steps

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- What the other parts of 79.1 supply for a cut: both lines exist up to every level below the modulus, stopped lines
and graphs are unique, a stopped line is an initial piece of the graph, and every growth has the law of a new cut.
`twoGraphs` allows the constant curve where a line does not land. That the lines land with probability one is NOT
supplied; landing with positive probability is part of step 1a. -/
def AnnularCut.linesGiven (p : PairParameters) (I : AnnularCut) : Prop :=
  I.twoGraphs p (I.experiment p) ∧
  (∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus → ∀ᵐ h ∂I.gaussian p, ∃ A, I.lineBefore p h s A ∧
    (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) ∧
    A.firstTime (pt '' {z : ℂ | z.re = I.modulus - 1/((n:ℝ)+1)}) = 1) ∧
  (∀ᵐ h ∂I.gaussian p, ∀ s A G, I.lineBefore p h s A → I.graphAt p h s G → A.Prefix G) ∧
  (∀ᵐ h ∂I.gaussian p, ∀ s A B, I.lineBefore p h s A → I.lineBefore p h s B → A.Prefix B ∨ B.Prefix A) ∧
  (∀ᵐ h ∂I.gaussian p, ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B) ∧
  ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- Step 1a (lem:matchkernel): the two lines cross with positive probability. -/
theorem crossing_positive (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    0 < I.successProbability p := by
  sorry

/-- Step 1b (lem:matchkernel): the selected pair has the two conditional laws. -/
theorem crossing_rules (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoRules p (I.selected p) := by
  sorry

/-- Check: the two steps are the clauses of 79.1 which nobody has. -/
example (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) :
    ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
      0 < I.successProbability p ∧ I.twoRules p (I.selected p) :=
  fun I hI hs hm => ⟨crossing_positive p hp hL I hI hs hm, crossing_rules p hp hL I hI hs hm⟩

end IGBlueprint

end Nc_Steps
end StepsForGroupL
