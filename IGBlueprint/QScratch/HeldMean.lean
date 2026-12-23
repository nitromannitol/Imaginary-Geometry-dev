import IGBlueprint.QScratch.PiecesGlue

/-!
# The held mean: the mean of the field given one of the two paths (words for means_exist, w3, for s1)

In a chamber of the held path the field is that of the chamber word in the chamber chart `g : H → D.U` (strip
coordinates), moved to the strip by the imaginary-geometry rule: `u = v.mean ∘ g⁻¹ + χ arg g'` (minus the angle
`d` when the moving path is the second one). The word fixes everything but the branch of `arg g'`, i.e. the winding
of the held path. The branch: cut the strip along the ONE lift `E` of the held path which bounds the chamber on the
positive side of its chart. In the component `Ω` which contains the chamber, take a chart `Φ : H → Ω` which keeps
the infinite end at infinity; its argument `α` is normalised to `π/2` on the straight outer edge (this does not
depend on `Φ`). Across `E` the two charts differ by a map `Φ⁻¹ ∘ g` which is real with positive derivative on an
interval of the positive half line, so `arg g'` is the branch with `arg g' - α ∘ Φ⁻¹ ∘ g → 0` there. No tangent of
the path and no Loewner chain is used. In a terminal chamber this gives the directions `π/2` and `-3π/2` of
`terminalWord` on the two parts of the outer edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- `Φ` maps `H` onto the component at `w₀` of the strip cut along `E`, keeping infinity; `α` is the argument of
`Φ'` which is `π/2` on the outer edge off `E`. -/
def SideChart (I : AnnularCut) (E : Curve) (w₀ : ℂ) (Φ : ℂ → ℂ) (α : ℂ → ℝ) : Prop :=
  QuantumZipper.K3.IsConformalOnto Φ QuantumZipper.H
      (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) w₀) ∧
    Tendsto Φ (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (cocompact ℂ) ∧
    Lift QuantumZipper.H Φ α ∧
    (∃ ξ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace ∧
      Tendsto Φ (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 ((I.modulus : ℂ) + y * Complex.I))) ∧
    ∀ ξ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace →
      Tendsto Φ (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 ((I.modulus : ℂ) + y * Complex.I)) →
        Tendsto α (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 (π / 2))

/-- `τ` is the argument of the derivative of the chart of the chamber `D`, on the branch given by the winding of the
lift (`B` or `C`) which carries a piece of the positive boundary. -/
def ChartTurn (I : AnnularCut) (B C : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  Lift QuantumZipper.H (localCoord D.chart) τ ∧
    ∃ x : ℝ, 0 < x ∧ ∃ E : Curve, (E = B ∨ E = C) ∧ (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) ∧
      ∃ (Φ : ℂ → ℂ) (α : ℂ → ℝ), SideChart I E (localCoord D.chart Complex.I) Φ α ∧
        Tendsto (fun ζ => τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)))
          (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)

/-- `m` is the held mean of the path `A` in the cut `I`; `second` says that the moving path is the second one. -/
def IsHeldMean (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (m : ℂ → ℝ) : Prop :=
  ∀ D ∈ I.disks A second, ∀ v : Word,
    ((Disjoint (closure D.U) I.oneEdge ∧ v = I.word p second A D) ∨
      ((closure D.U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A D v)) →
    ∀ τ : ℂ → ℝ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ →
      ∀ ζ ∈ QuantumZipper.H, ∀ w : ℂ, pt w = D.chart (pt ζ) →
        m (value (I.logPoint w)) = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) +
          AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w

/-- `A` is the held member of an ordered crossing pair. Ordering of the lifts of `A` alone, or `A` being a simple
crossing, is not enough: a bubble of a lift against the base can then be a chamber with no outer edge (s1). -/
def HeldPath (I : AnnularCut) (A : Curve) (second : Bool) : Prop :=
  ∃ A' : Curve, I.ordered (if second then (A, A') else (A', A))

/-- Each chamber chart has one argument on the branch. -/
theorem chartTurn_exists (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve)
    (second : Bool) (hA : HeldPath I A second) (D : Chamber) (hD : D ∈ I.disks A second) :
    ∃ τ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  sorry

theorem chartTurn_unique (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (D : Chamber) (hD : D ∈ I.disks A second) (τ τ' : ℂ → ℝ)
    (h : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ)
    (h' : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ') : EqOn τ τ' QuantumZipper.H := by
  sorry

end IGBlueprint.E3
