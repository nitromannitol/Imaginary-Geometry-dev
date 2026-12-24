import IGBlueprint.Lib.PrintedP4UnionLaw

/-! The whole interior line as given data: its lifted logarithm and its closed trace. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

/-- The whole interior line: its lifted logarithm at all live rational times. -/
def rayWhole {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) : ℚ → ℂ := fun q =>
  if (q : ℝ) ∈ (Passage.ray hWin z (γ ω) k θ).I
  then Ray.logPath (around hWin z) (γ ω) q else 0

/-- The closed trace of the whole interior line. -/
def rayAll {Ω : Type} (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) : Set ℂ :=
  let A := Passage.ray hWin z (γ ω) k θ
  closure (A.pos '' A.I)

end IGBlueprint.PrintedIV
