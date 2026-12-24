import IGBlueprint.S39Trial
import IGBlueprint.S26Inverse
import IGBlueprint.S35Fusion
import IGBlueprint.Lib.P6bDefs

/-!
# Imaginary Geometry IV, Theorem 1.10 at kappa = 2: the words of the further cases

The definitions used by the statements of `Lib/PrintedP6c.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.P6b

/-! ### The words of the hypotheses -/

/-- The mean is bounded near every one-point component in the plane. -/
def boundedAtPunctures (U : Window) (m : ℂ → ℝ) : Prop :=
  ∀ p : ℂ, IsComp (onSphere U)ᶜ {pt p} →
    ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U, ‖v - p‖ < r → |m v| ≤ C

/-- The component of the sphere complement through infinity has more than one point. -/
def p6cThickAtInfinity (U : Window) : Prop :=
  ∀ A, IsComp (onSphere U)ᶜ A → pole ∈ A → A.Nontrivial

/-- The line from `z` leaves every disk for good. -/
def goesToInfinity (U : Window) (z : ℂ) (γ : Ray) : Prop :=
  ∀ R : ℝ, ∃ i, ∀ t, Ray.live (around U z) γ t → Ray.endTime (around U z) γ i < t →
    R < ‖Ray.atPoint U z γ t‖

/-- The part of the complement in the annulus between the radii `2^j` and `2^(j+1)`. -/
def shellPart (U : Window) (j : ℕ) : Set ℂ :=
  {v | (2 : ℝ) ^ j ≤ ‖v‖ ∧ ‖v‖ ≤ 2 ^ (j + 1)} \ points U

/-- The open annulus between the radii `2^(j-1)` and `2^(j+2)`. -/
def shellWindow (j : ℕ) : Window :=
  win {v | (2 : ℝ) ^ j / 2 < ‖v‖ ∧ ‖v‖ < 2 ^ (j + 2)}

/-- The complement is not thin at infinity: the capacities of its dyadic parts have infinite sum. -/
def notThinAtInfinity (U : Window) : Prop :=
  ¬Summable fun j => capacity (shellWindow j) (shellPart U j)

/-- The domains: the complement is compact in the plane and the mean is bounded near infinity.
Nothing is asked of the components of the complement. -/
structure P6cDom (U : Window) (m : ℂ → ℝ) (a : ℂ) : Prop where
  mean : properMean U m
  outer : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U
  bounded : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U → |m v| ≤ C
  centre : a ∉ points U

/-- Two samples which share their observed and additional lines, over such a domain. -/
structure P6cPair {Ω : Type} [MeasurableSpace Ω] {U : Window} (a : ℂ) (P : Measure Ω)
    (m : ℂ → ℝ) (θ : ℝ) (z w : ℕ → ℂ) (A B : TreeSample U Ω) : Prop where
  dom : P6cDom U m a
  labels : range w = dyadicSeeds U
  distinct : Function.Injective w
  l : A.valid P m 2 θ z w
  r : B.valid P m 2 θ z w
  indep : IndependentOver P A.field A.extra
  mates : P.map A.extra = P.map B.extra
  same : A.observedAt z =ᵐ[P] B.observedAt z
  extra : A.additional w =ᵐ[P] B.additional w

/-- The inverted picture of the lines from the first `N` labels which satisfy `S`. -/
def firstLines (a : ℂ) (Y : ℕ → OpenPath) (S : ℕ → Prop) (N : ℕ) : Set ℂ :=
  ⋃ (i : ℕ) (_ : i < N) (_ : S i), push a '' branch (Y i)

/-- The least Dirichlet energy of a test function of `W` which is 1 near `K` and 0 near `B`;
`⊤` when there is no such function. -/
def testSeparation (W : Window) (K B : Set ℂ) : ℝ≥0∞ :=
  ⨅ (φ : Test W) (_ : (∀ y ∈ points W, y ∈ closure K → ∀ᶠ v in 𝓝 y, φ v = 1) ∧
      ∀ y ∈ points W, y ∈ closure B → ∀ᶠ v in 𝓝 y, φ v = 0),
    ENNReal.ofReal (energy (points W) φ)

/-- The separation of the escaping lines from the other lines among the first `N`. -/
def escapeSeparation (U : Window) (a : ℂ) (Y : ℕ → OpenPath) (N : ℕ) : ℝ≥0∞ :=
  testSeparation (Dt U a) (firstLines a Y (Esc U a Y) N)
    (firstLines a Y (fun i => ¬Esc U a Y i) N)

end IGBlueprint.PrintedIV
