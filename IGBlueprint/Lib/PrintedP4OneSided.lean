import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.GateLines
import IGBlueprint.Arrivals
import IGBlueprint.Lib.N62_8FinDefs

/-!
# Two stopped flow lines: the words of the one-sided finiteness

In a component of the complement of two stopped flow lines, at every prime end outside a finite set the chart has a
limit, and either the limit is a point of the real line off both lines, or near that prime end the component is bounded
by ONE of the two lines: there is a side chart of that line whose half disk lies in the component. Nothing is asked of
the other line, which may come to the same point from the far side. The limit may be a point of the real line which the
line touches.

Definitions only: `RoundDomain`, `ChartIn`, `FiniteOneSided`. The components are read through a disk or a round annulus
(a component around a line which has not yet met the other line or the real line is not simply connected). The statement
which is proved, for several lines, is `one_sided_ends_many` of `PrintedP4OneSidedMany`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- The unit disk, or a round annulus in it with outer circle the unit circle. -/
def RoundDomain (D : Set ℂ) : Prop :=
  D = ball 0 1 ∨ ∃ s ∈ Ico (0 : ℝ) 1, D = ball 0 1 \ closedBall 0 s

/-- A side chart of `c` at `p`, at a time of `T`, with its half disk in `V` and covering `W`. -/
def ChartIn (c : Passage) (T : Set ℝ) (V : Set ℂ) (p : ℂ) (W : Set ℂ) : Prop :=
  ∃ σ r₀ r Φ L α ρ, SideChart c σ r₀ r Φ L α ρ ∧ MapsTo Φ (halfDisk r) V ∧ r₀ ∈ T ∧ c.pos r₀ = p ∧
    W ⊆ Φ '' halfDisk r

/-- **Finitely many exceptional prime ends, one-sided**, of `V` for the two passages `A`, `B` with stopped traces `E`,
`F`, allowed times `TA`, `TB` and jump points `J` of the boundary data. -/
def FiniteOneSided (A B : Passage) (TA TB : Set ℝ) (E F : Set ℂ) (J : Finset ℝ) (V : Set ℂ) : Prop :=
  ∀ D, RoundDomain D → ∀ f : ℂ → ℂ, IsConformalBijection f D V →
    ∃ Q : Set ℂ, Q.Finite ∧ ∀ q ∈ frontier D, q ∉ Q → ∃ p : ℂ, Tendsto f (𝓝[D] q) (𝓝 p) ∧
      ((∃ y : ℝ, p = y ∧ p ∉ E ∧ p ∉ F ∧ y ∉ J) ∨
        ∃ δ > 0, ChartIn A TA V p (f '' (D ∩ ball q δ)) ∨ ChartIn B TB V p (f '' (D ∩ ball q δ)))

end IGBlueprint.PrintedIV
