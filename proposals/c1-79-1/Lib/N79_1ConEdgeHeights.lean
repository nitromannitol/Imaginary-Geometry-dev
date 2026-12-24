import IGBlueprint.Lib.N79_1SndJExtends

/-! ## The left heights of a grown cut and of the cut it was grown from agree on the old edge -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- A deterministic statement. `J` is grown from `I` (the premises are those of `AtGrown`: `GrownAt I A T J` and
`Reads I (A.part 0 T) J Φ`), and `Φc` is the extension of `Φ` to the closed strip. Where `Φc` takes the inner edge of
`J` to the inner edge of `I` around a height `y0`, the two left heights agree around `y0`. -/
def EdgeHeights (p : PairParameters) : Prop :=
  AtGrown p fun I J _ Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ y0 : ℝ,
    (∀ᶠ y : ℝ in 𝓝 y0, (Φc ((y : ℂ) * Complex.I)).re = 0) →
      ∀ᶠ y : ℝ in 𝓝 y0, leftHeight p J y = leftHeight p I (Φc ((y : ℂ) * Complex.I)).im

/-- Deterministic too. A point `y0` of the old edge is not at a driver of `J` or of `I`; a force mark of `I` can only come
from the force mark of `J` of the same turn; and `y0` lies on the same side of the force mark of `J` as its image does
of the force mark of `I`. (When line 1 touched the force arc, `Φc` takes the force mark of `J` to the contact point, not to
the force mark of `I`; the statement is still meant to hold.) -/
def EdgeSides (p : PairParameters) : Prop :=
  AtGrown p fun I J _ Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → ∀ y0 : ℝ,
    (∀ᶠ y : ℝ in 𝓝 y0, (Φc ((y : ℂ) * Complex.I)).re = 0) →
      (∀ n : ℤ, y0 ≠ J.driver + fullTurn * n) ∧
      (∀ n : ℤ, (Φc ((y0 : ℂ) * Complex.I)).im ≠ I.driver + fullTurn * n) ∧
      (∀ n : ℤ, (Φc ((y0 : ℂ) * Complex.I)).im = I.force + fullTurn * n → y0 = J.force + fullTurn * n) ∧
      (y0 ≠ J.force → 0 < (y0 - J.force) * ((Φc ((y0 : ℂ) * Complex.I)).im - I.force))

/-- What is to be proved. If a clause is false as written, say which and why; do not change it silently. -/
def EdgeHeightsGoal : Prop := ∀ p : PairParameters, p.good → EdgeHeights p ∧ EdgeSides p

end IGBlueprint.Root79Line2
