import IGBlueprint.Lib.N79_1SndJExtends

/-! ## The edge clause in small half discs, in the form of `linesGiven` -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-- **Named hypothesis (group L).** At every contact of line 1 of a cut with its inner edge, at a time `t > 0`, the line runs, around
the time `t`, along a line of the edge in a half disc of radius below any given `r`. -/
def EdgeSmall (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p, ∀ A : Curve, J.lineBefore p h true A →
    ∀ r : ℝ, 0 < r → ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ J.base →
      ∃ (c ε : ℚ) (y a b : ℝ), EdgeOk p J true (c,ε,y) ∧ (ε:ℝ) < r ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (J.edgeLine p true c ε y h)

end IGBlueprint.Root79Line2
