import IGBlueprint.Lib.N79_1HitHitRoot

/-!
# 79.1: what the step `TailAE` needs from the tail of line 2

The statement uses only definitions which both builds have; the import line is the only difference between them.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory Set

/-- For almost every field on which line 1 lands: line 2 has a stopped tail in every cut along line 1. -/
def TailRest (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, Lands p I h false →
    ∀ J : AnnularCut, J.marked → J.separated → J.outer = I.outer →
      ∀ A T Φ Φc, I.lineBefore p h false A → GrownAt I A T J → Reads I (A.part 0 T) J Φ →
        IGBlueprint.Root79Tail.Closes I J Φ Φc → ∃ B C, I.lineBefore p h true B ∧ IsStoppedTail I J Φc B C

end IGBlueprint.Root79Line2
