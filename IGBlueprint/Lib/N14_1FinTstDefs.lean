import IGBlueprint.Lib.N14_1FinTstFrm
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.CutRecords
import IGBlueprint.StripChain
import IGBlueprint.Bridges

/-!
# Node 14.1, uniqueness: the steps

The scales are the levels `-n` and `n` of the logarithmic strip. A window of half height `A` at a level `h`
is read from the curve recentred at `h`.

* `arc A c`: the part of `c` from the last visit of the level `-A` before the first visit of the level `A`.
* `Win A ρ h γ c`: this arc of the recentred curve is `ρ`-close to `γ`, and `c` does not return.
* `Model a θ γ`: the arcs around which the left curve is tested: simple, without an interval of the left
  wall, and off the sector of the angles up to `2 θ` at the right wall.
* `LongL`, `RightD`: the longer left test (windows `4 a`) and the right test (windows `2 a`, around a
  straight ray of the angle `θ`), in both windows.
* **`Trans11_4 k w`**: the single transition of node 11.4, the only hypothesis of the proof.
* `Overlap k w`, `Cover k w`: the two other steps. The assembly is in `N14_1FinTstAsm.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint

/-- The level of the window at the end `e`. -/
def lev (n : ℕ) (e : End) : ℝ := e.sign * n

/-- From the last visit of the level `-A` before the first visit of the level `A`. -/
def arc (A : ℝ) (c : Curve) : Curve := ((c.through (atLevel A)).rev.through (atLevel (-A))).rev

/-- The test of a window: closeness to a model, and no returns near its two ends. The two bands of no return reach over the levels `h ± A`
(from `h ± 7 A / 8` to `h ± 15 A / 16`), so that the arc between the levels `h ± A` cannot begin after a curve which was in the window before. -/
def Win (A ρ h : ℝ) (γ c : Curve) : Prop :=
  dist (arc A (moveHeight h c)) γ < ρ ∧ noReturn (h + 29 * A / 32) (A / 32) c ∧
    noReturn (h - 29 * A / 32) (A / 32) c

/-- The straight ray of the angle `θ` between the levels `-2 a` and `2 a`. -/
def radial (a θ : ℝ) : Curve := Curve.ofFun fun t => logPoint ⟨-(2 * a) + 4 * a * t, θ⟩

/-- The straight chord along the imaginary axis. -/
def axis : Curve := Curve.ofFun fun t => if t < 1 then pt (((t / (1 - t) : ℝ) : ℂ) * Complex.I) else pole

/-- The models of the left curve in a window. -/
structure Model (a θ : ℝ) (γ : Curve) : Prop where
  simple : γ.Simple
  sub : γ.trace ⊆ closure half ∩ band 0 (4 * a)
  start : γ.start ∈ atLevel (-(4 * a))
  finish : γ.finish ∈ atLevel (4 * a)
  wall : noRealInterval γ .left
  clear : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ 2 * θ → logPoint ζ ∉ γ.trace

/-- The left curves. -/
structure Lft (x : Curve) : Prop where
  chord : halfChord x
  simple : x.Simple
  off : Disjoint x.openTrace Side.right.physicalRay

/-- The right curves. -/
structure Rgt (y : Curve) : Prop where
  chord : halfChord y
  simple : y.Simple
  off : Disjoint y.openTrace Side.left.physicalRay

/-- The longer left test. -/
def LongL (a ρ : ℝ) (n : ℕ) (γ : End → Curve) : Set Curve := {x | ∀ e, Win (4 * a) ρ (lev n e) (γ e) x}

/-- The right test. -/
def RightD (a θ ρ : ℝ) (n : ℕ) : Set Curve := {y | ∀ e, Win (2 * a) ρ (lev n e) (radial a θ) y}

/-- The conditional law of the right curve given the left curve. -/
def lawR (k : ℝ) (w : Word) (x : Curve) : Measure Curve := shoreLaw k w x (alongRay .right) false true

/-- The conditional law of the left curve given the right curve. -/
def lawL (k : ℝ) (w : Word) (y : Curve) : Measure Curve := shoreLaw k w (alongRay .left) y true false

/-- A left curve with standard ends: along the imaginary axis below the level `-(n + 5 a)` and above the
level `n + 5 a`, and off the sector of the angles up to `3 θ / 2` outside the levels up to `n - 3 a`. -/
structure Filled (a θ : ℝ) (n : ℕ) (z : Curve) : Prop where
  left : Lft z
  ends : takeStubs (n + 5 * a) z = takeStubs (n + 5 * a) axis
  clear : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ 3 * θ / 2 → n - 3 * a ≤ |ζ.re| → logPoint ζ ∉ z.trace

/-- **The bounds of one transition at one level**, for the right test `D`, the longer left test `E`, the
shorter left test `A`, the reading `L` of the central left record, its completion `fil` with standard ends,
the reading `R` of the central right record and the reference kernels `B`, `B'`. -/
structure Step (k : ℝ) (w : Word) (a θ : ℝ) (n : ℕ) (M : ℝ≥0∞) (ε : ℝ) (D E A : Set Curve)
    (L fil R : Curve → Curve) (B B' : Kernel Curve Curve) : Prop where
  measA : MeasurableSet A
  measL : Measurable L
  measF : Measurable fil
  finB : IsFiniteKernel B
  finB' : IsFiniteKernel B'
  sub : ∀ x ∈ E, Lft x → x ∈ A
  near : ∀ x ∈ A, dist (L x) x ≤ ε
  fil_mem : ∀ x ∈ E, Lft x → fil (L x) ∈ A ∧ Filled a θ n (fil (L x)) ∧ L (fil (L x)) = L x
  fwd_up : ∀ x ∈ A, Lft x → ((lawR k w x).restrict D).map R ≤ M • B (L x)
  fwd_low : ∀ x ∈ E, Lft x → B (L x) ≤ M • ((lawR k w x).restrict D).map R
  bwd_up : ∀ y ∈ D, Rgt y → ((lawL k w y).restrict A).map L ≤ M • B' (R y)
  bwd_low : ∀ y ∈ D, Rgt y → B' (R y) ≤ M • ((lawL k w y).restrict A).map L

/-- **The single transition of node 11.4** in both sampling orders. The bound `M` depends on the models of
the left curve but not on the level `n`; the right test and the reading of the right record are common to
all left models. -/
def Trans11_4 (k : ℝ) (w : Word) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < π / 8 →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ R : ℕ → Curve → Curve, (∀ n, Measurable (R n)) ∧
      ∀ γ : End → Curve, (∀ e, Model a θ (γ e)) →
        ∃ (ρ₁ : ℝ) (M : ℝ≥0∞) (N : ℕ) (ε : ℕ → ℝ), 0 < ρ₁ ∧ M ≠ ∞ ∧ Tendsto ε atTop (𝓝 0) ∧
          ∀ n, N ≤ n → ∃ (A : Set Curve) (L fil : Curve → Curve) (B B' : Kernel Curve Curve),
            Step k w a θ n M (ε n) (RightD a θ ρ₀ n) (LongL a ρ₁ n γ) A L fil (R n) B B'

/-- **The overlap**: for two left curves with the same standard ends the conditional laws of the right curve
have a common part on the right test. -/
def Overlap (k : ℝ) (w : Word) : Prop :=
  ∀ a, 0 < a → ∀ θ, 0 < θ → θ < π / 8 → ∀ ρ, 0 < ρ → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z z',
    Filled a θ n z → Filled a θ n z' → ∀ R : Curve → Curve, Measurable R →
      ¬ ((lawR k w z).restrict (RightD a θ ρ n)).map R ⟂ₘ ((lawR k w z').restrict (RightD a θ ρ n)).map R

/-- The left curves whose two windows are in the families `K`, without returns. -/
def InK (a : ℝ) (n : ℕ) (K : End → Set Curve) : Set Curve :=
  {x | ∀ e, arc (4 * a) (moveHeight (lev n e) x) ∈ K e ∧
    noReturn (lev n e + 29 * (4 * a) / 32) (4 * a / 32) x ∧
    noReturn (lev n e - 29 * (4 * a) / 32) (4 * a / 32) x}

/-- **The cover**: with probability at least one half the two windows of the left curve are in compact
families of models. -/
def Cover (k : ℝ) (w : Word) : Prop :=
  ∀ a₀ : ℝ, 0 < a₀ → ∃ a, a₀ ≤ a ∧ ∃ θ, 0 < θ ∧ θ < π / 8 ∧ ∃ K : End → Set Curve,
    (∀ e, IsCompact (K e) ∧ ∀ γ ∈ K e, Model a θ γ) ∧
    ∀ σ, Bichord k w σ → ∃ N : ℕ, ∀ n, N ≤ n → 1 / 2 ≤ (σ.map Prod.fst) (InK a n K)

end IGBlueprint.Lib.N14_1FinTst
