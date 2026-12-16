import IGBlueprint.Derivatives

/-!
# The three laws of Yu, Proposition 2.1

Definitions used by the statement `IGBlueprint.External.Yu.prop_2_1` (arXiv 2211.04581v2, Prop. 2.1).
The correspondence with the printed objects is described in the docstring of that file.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.YuWays

open IGBlueprint

/-- Yu's one-sided factor `∏_{i ≥ 1} D(x^{i,q}) ^ α^{i,q}`, for a reading `D` of `|x ψ'(x)|`.
A pair at position `0` (`i = 0`, `α^{0,q} = 0`) contributes `1`. -/
def yuFactor (l : Marks) (α : ℝ → ℝ) (D : ℝ → ℝ) : ℝ :=
  ∏ i : Fin l.length, if (l.get i).1 = 0 then 1 else D (l.get i).1 ^ α (l.get i).1

/-- `ρ̃ = (ρ + 2 + ρ^L ; −ρ − 2 + ρ^R)`: the shift goes to the marks `0^∓`. -/
def tildeWord (w : Word) (ρ : ℝ) : Word := ⟨(0, ρ + 2) :: w.left, (0, -ρ - 2) :: w.right⟩

/-- First bullet: `η₁ ∼ SLẼ_κ(ρ; α)`, then `η₂ ∼ SLẼ_κ(ρ; ρ̃^R; 0; α^R)` in the right part of
`H \ η₁` with force points `(0^-; x^R)`. Value on `A × B`. -/
def firstWay (k ρ : ℝ) (w : Word) (αL αR : ℝ → ℝ) (A B : Set Curve) : ℝ≥0∞ :=
  ∫⁻ c in A, ENNReal.ofReal (yuFactor w.left αL (sideD c) * yuFactor w.right αR (sideD c)) *
    ∫⁻ y in B, ENNReal.ofReal (yuFactor w.right αR (withinHolderD c y))
      ∂(holderDraw k (tildeWord w ρ) .right ρ c) ∂(chordal k w)

/-- Second bullet: `η₂ ∼ SLẼ_κ(ρ̃; α)`, then `η₁ ∼ SLẼ_κ(ρ^L; ρ; α^L; 0)` in the left part of
`H \ η₂` with force points `(x^L; 0^+)`. Value on `A × B` (`η₁ ∈ A`, `η₂ ∈ B`). -/
def secondWay (k ρ : ℝ) (w : Word) (αL αR : ℝ → ℝ) (A B : Set Curve) : ℝ≥0∞ :=
  ∫⁻ y in B, ENNReal.ofReal (yuFactor (tildeWord w ρ).left αL (sideD y) *
      yuFactor (tildeWord w ρ).right αR (sideD y)) *
    ∫⁻ c in A, ENNReal.ofReal (yuFactor w.left αL (withinHolderD y c))
      ∂(holderDraw k w .left ρ y) ∂(chordal k (tildeWord w ρ))

/-- Third bullet: `η₁ ∼ SLE_κ(ρ)`, then `η₂ ∼ SLE_κ(ρ; ρ̃^R)` in the right part of `H \ η₁` with
force points `(0^-; x^R)`, the pair weighted by
`∏_{i ≥ 1} |x^{i,L} (ψ^{i,L}_{η₁})'(x^{i,L})|^{α^{i,L}} · ∏_{i ≥ 1} |x^{i,R} (ψ^{i,R}_{η₂})'(x^{i,R})|^{α^{i,R}}`.
Value on `A × B`. -/
def thirdWay (k ρ : ℝ) (w : Word) (αL αR : ℝ → ℝ) (A B : Set Curve) : ℝ≥0∞ :=
  ∫⁻ c in A, ∫⁻ y in B, ENNReal.ofReal (yuFactor w.left αL (sideD c) * yuFactor w.right αR (sideD y))
    ∂(holderDraw k (tildeWord w ρ) .right ρ c) ∂(chordal k w)

end IGBlueprint.Lib.YuWays
