import IGBlueprint.S79GaussianData

/-! # 79.1: the edge clause of line 1 in half discs below any radius

`EdgeSmall` is the clause of `AnnularCut.follows` at the inner edge, for line 1 of a cut, with the radius of the half disc below
any given `r > 0`. Only times `0 < t < 1` are asked for. It is used for the second line (`SecondRemainder`). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.EdgeSmall79

open IGBlueprint AnnularCut MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-- An edge line as the edge clause of `AnnularCut.follows` uses it. -/
def EdgeOk (p : PairParameters) (I : AnnularCut) (s : Bool) : ℚ × ℚ × ℝ → Prop
  | (c,ε,y) => 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      (y = (if s then I.force else I.driver) ∨ ∃ x : ℚ, y = x) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

/-- At every contact of line `true` of a cut with its inner edge, at a time `t > 0`, the line runs, around the time `t`, along a
line of the edge in a half disc of radius below any given `r`. -/
def EdgeSmall (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → J.separated → ∀ᵐ h ∂J.gaussian p, ∀ A : Curve, J.lineBefore p h true A →
    ∀ r : ℝ, 0 < r → ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ J.base →
      ∃ (c ε : ℚ) (y a b : ℝ), EdgeOk p J true (c,ε,y) ∧ (ε:ℝ) < r ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (J.edgeLine p true c ε y h)

theorem edgeSmall (p : PairParameters) (hp : p.good) : EdgeSmall p := by
  sorry

end IGBlueprint.EdgeSmall79
