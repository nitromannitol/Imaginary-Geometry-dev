import IGBlueprint.PlaneGrowth

/-!
# Piece 8c, words: contact pairs and repeat times

`contactPairs l`: the pairs of times at which a logarithmic lift `l` of a ray meets its neighbour `l + 2πi`.
`repeatTimes η`: the times at which `η` is at a point which it has visited before.
Text: `paper/parts/11-geometry.tex`, subsection "Two translates in the disk problem" (the pairs `(s,u)`, "repeat").
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Real

namespace MoT.S08C

/-- The contact pairs `𝒫` of a logarithmic lift `l`: the pairs `(s, u)` with `l s = l u + 2πi`. -/
def contactPairs (l : ℝ → ℂ) : Set (ℝ × ℝ) := {x | l x.1 = l x.2 + 2 * π * Complex.I}

/-- The repeat times `R` of a path: the times `v` with an earlier visit to the same point. -/
def repeatTimes (η : ℝ → ℂ) : Set ℝ := {v | ∃ u < v, η u = η v}

end MoT.S08C
