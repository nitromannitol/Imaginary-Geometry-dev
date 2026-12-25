import IGBlueprint.S73ChangesData
import IGBlueprint.S04Path
import IGBlueprint.Lib.N76_5Facts
import IGBlueprint.Lib.N76_5Clock
import IGBlueprint.Lib.N76_5Radial

/-!
# Lemma 76.5, far field: the three statements from which the bound is assembled

`FarClockStmt` bounds the seam clock at the far radii, `FarBoundStmt` compares the radial reading of
the field with one test function of the reference surface, and `FarRefStmt` bounds the constants of
the reference surface by one measurable finite number.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real ContDiff

namespace IGBlueprint.N765

open IGBlueprint
open IGBlueprint.Lib.N76_5Tail

/-- Two seams `A`, `A'` with clocks `clk`, `clk'`, and a map `f` of the region `V` which carries
`A` to `A'` after the clock `x₀`, affinely in the clocks. `A` stays in the disc of radius `R` up to
the clock `x₀`, and the inverse of `f` moves every point `w` with `2 * R' ≤ ‖w‖` to modulus at least
`R * ‖w‖ / (K * R')`. If `A'` reaches a point of modulus at least `3 * K * K₀ * R'` at the time
`τ'`, then `A` first reaches each radius `r ∈ [K₀ * R, e * K₀ * R]` at a clock between `x₀` and the
clock which corresponds to `τ'`. -/
def FarClockStmt : Prop :=
  ∀ (A A' : Curve) (clk clk' : ℝ → ℝ) (f : SphereMap) (V : Set Sph) (x₀ lam κ R R' K K₀ : ℝ),
    ContinuousOn clk (Ico 0 1) → StrictMonoOn clk (Ico 0 1) → clk 0 = 0 →
    Tendsto clk (𝓝[<] 1) atTop → StrictMonoOn clk' (Ico 0 1) → A.start = pt 0 →
    0 < x₀ → 0 < lam → 0 < R → 0 < R' → 1 ≤ K → 2 ≤ K₀ →
    f pole = pole →
    (∀ τ ∈ Ico (0 : ℝ) 1, clk τ ≤ x₀ → ∃ z : ℂ, A.run τ = pt z ∧ ‖z‖ ≤ R) →
    (∀ τ ∈ Ico (0 : ℝ) 1, x₀ < clk τ → A.run τ ∈ V) →
    (∀ τ ∈ Ico (0 : ℝ) 1, x₀ ≤ clk τ → ∃ τ' ∈ Ico (0 : ℝ) 1,
      clk' τ' = lam * clk τ + κ ∧ f (A.run τ) = A'.run τ') →
    InjOn (localCoord f) {z : ℂ | pt z ∈ V} →
    (∀ w : ℂ, 2 * R' ≤ ‖w‖ → ∃ z : ℂ, pt z ∈ V ∧ localCoord f z = w ∧
      R * ‖w‖ / (K * R') ≤ ‖z‖) →
    ∀ τ' ∈ Ico (0 : ℝ) 1, ∀ w : ℂ, A'.run τ' = pt w → 3 * K * K₀ * R' ≤ ‖w‖ →
      lam * x₀ + κ < clk' τ' →
      ∀ r ∈ Icc (K₀ * R) (Real.exp 1 * (K₀ * R)),
        x₀ ≤ clk (A.firstRadius r) ∧
          clk (A.firstRadius r) ≤ x₀ + (clk' τ' - (lam * x₀ + κ)) / lam

/-- The reading at scale `y`, for `exp (-y)` comparable with the radius `R`, is the value of the
reference field on a test function of an annulus and norm fixed by the dyadic size of `R'`, up to
a constant times `1 + |log R'|`. -/
def FarBoundStmt : Prop :=
  ∀ (γ : ℝ), 0 < γ → ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ), (∀ t, 0 ≤ φ t) →
  ∀ (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1), ∫ v, φ v = 1 → ∀ (K K₀ : ℝ), 1 ≤ K → 3000 * K ^ 3 ≤ K₀ →
  ∃ B c₁ c₂ : ℤ → ℝ, (∀ k, 0 < c₁ k) ∧
      ∀ (f : SphereMap) (V : Set Sph) (h h' : PlaneField) (lam : ℝ), FieldAgrees γ lam f V h h' →
      ∀ (O : Set ℂ), O = {z : ℂ | pt z ∈ V ∧ z ≠ 0} → IsOpen O →
      DifferentiableOn ℂ (localCoord f) O → InjOn (localCoord f) O →
      ∀ (G : ℂ → ℂ) (R R' a b : ℝ), 0 < R → 0 < R' → 0 < a → 0 < b →
      {z : ℂ | R < ‖z‖} ⊆ O → {w : ℂ | R' < ‖w‖} ⊆ localCoord f '' O →
      R' ≤ 48 * (a * R) → a * R ≤ 48 * K ^ 2 * R' → a * b ≤ K ^ 2 → 1 ≤ K ^ 2 * (a * b) →
      (∀ z ∈ O, G (localCoord f z) = z) → DifferentiableOn ℂ G (localCoord f '' O) →
      (∀ w : ℂ, 2 * R' ≤ ‖w‖ → b * ‖w‖ / K ≤ ‖G w‖ ∧ ‖G w‖ ≤ K * (b * ‖w‖) ∧
        b / K ≤ ‖deriv G w‖ ∧ ‖deriv G w‖ ≤ K * b) →
      (∀ z : ℂ, 2 * R ≤ ‖z‖ → a * ‖z‖ / K ≤ ‖localCoord f z‖ ∧
        ‖localCoord f z‖ ≤ K * (a * ‖z‖) ∧
        a / K ≤ ‖deriv (localCoord f) z‖ ∧ ‖deriv (localCoord f) z‖ ≤ K * a) →
      ∀ y : ℝ, K₀ * R ≤ Real.exp (-y) → Real.exp (-y) ≤ Real.exp 1 * (K₀ * R) →
        ∃ ψ : PlaneTest,
          tsupport ψ ⊆ {w : ℂ | c₁ ⌈Real.logb 2 R'⌉ ≤ ‖w‖ ∧ ‖w‖ ≤ c₂ ⌈Real.logb 2 R'⌉} ∧
          IGBlueprint.sobolevSq (1 / 8) ψ ≤ B ⌈Real.logb 2 R'⌉ ∧
          |h (radT hφ hφs y) - quantumQ γ * y - h' ψ + 2 / γ * Real.log lam|
            ≤ quantumQ γ * (|Real.log R'| + Real.log 48 + 3 * Real.log K + Real.log K₀ + 1)

/-- The left length of the bead `n`. -/
def farLen (γ : ℝ) (D : BeadSequence) (n : ℕ) : ℝ := ((D n).2.length γ .left univ).toReal

/-- The seam clock three quarters along the left shore of the bead `n`. -/
def farMeet (γ : ℝ) (D : BeadSequence) (n : ℕ) : ℝ :=
  (beadTotals γ D (Ioo 0 (D n).1)).1 + 3 * farLen γ D n / 4

/-- The clock `farMeet` lies on both shores of the bead `n`. -/
def farGood (γ : ℝ) (D : BeadSequence) (n : ℕ) : Prop :=
  0 < farLen γ D n ∧ (beadTotals γ D (Ioo 0 (D n).1)).2 < farMeet γ D n ∧
    farMeet γ D n < (beadTotals γ D (Ioo 0 (D n).1)).2 + ((D n).2.length γ .right univ).toReal

/-- For each good bead the radius `R` of its overlap loop, the logarithm of its left length, a time
at which the seam is at modulus `K₁ * R` or more, and the values of the field on the tests of a
fixed annulus and Sobolev ball, chosen by the dyadic size of `R`, are all controlled by one number
`V` which is measurable in the sample and finite. -/
def FarRefStmt : Prop :=
  ∀ (γ : ℝ), γ ∈ Ioo (0 : ℝ) 2 → ∀ (K₁ : ℝ), 2 ≤ K₁ → ∀ (B c₁ c₂ : ℤ → ℝ), (∀ k, 0 < c₁ k) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (D : Ω → BeadSequence) (A : Ω → Curve) (h : Ω → PlaneField),
  Measurable D → Measurable A → Measurable h →
  ∃ V : Ω → ℕ → ℝ≥0∞, (∀ n, Measurable fun x => V x n) ∧
    ∀ x, IGBlueprint.Lib.N76_5Tail.Chain γ (D x) (A x) →
      NegSobolev (1 / 8) (restrictField (win {z : ℂ | z ≠ 0}) (h x)) →
      ∀ n, V x n < ⊤ ∧ (farGood γ (D x) n → ∀ M : ℝ, V x n ≤ ENNReal.ofReal M →
          ∃ yL yR R : ℝ, OverlapAt γ (D x) n (farMeet γ (D x) n) yL yR ∧ 0 < R ∧
            (∀ z : ℂ, pt z ∈ overlapLoop (D x n).2 yL yR → ‖z‖ ≤ R) ∧
            (∃ z : ℂ, pt z ∈ overlapLoop (D x n).2 yL yR ∧ ‖z‖ = R) ∧
            |Real.log R| ≤ M ∧ |Real.log (farLen γ (D x) n)| ≤ M ∧
            (∃ τ ∈ Ico (0 : ℝ) 1, ∃ w : ℂ, (A x).run τ = pt w ∧ K₁ * R ≤ ‖w‖ ∧
              farMeet γ (D x) n < clk γ (D x) τ ∧ clk γ (D x) τ ≤ farMeet γ (D x) n + M) ∧
            ∀ ψ : PlaneTest,
              tsupport ψ ⊆ {w : ℂ | c₁ ⌈Real.logb 2 R⌉ ≤ ‖w‖ ∧ ‖w‖ ≤ c₂ ⌈Real.logb 2 R⌉} →
              IGBlueprint.sobolevSq (1 / 8) ψ ≤ B ⌈Real.logb 2 R⌉ → |h x ψ| ≤ M)

end IGBlueprint.N765
