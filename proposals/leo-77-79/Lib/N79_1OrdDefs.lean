import IGBlueprint.S79GaussianData

/-!
# Node 79.1: the two lines are ordered

The text of `Good` and `OrderedLines` is that of `Cross79.lean` of group A (06c06651), word for word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Ord

open IGBlueprint IGBlueprint.AnnularCut

def Good (p : PairParameters) (I : AnnularCut) : Prop :=
  I.marked ∧ I.separated ∧ I.outer.matched p

/-- (b) When both lines land, the pair satisfies all conditions of a crossing except the places of landing. -/
def OrderedLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve,
    I.graphAt p h false A → I.graphAt p h true B → I.ordered (A, B)

end IGBlueprint.Lib.N79_1Ord
