import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.GateLines
import IGBlueprint.Arrivals
import IGBlueprint.Lib.N62_8FinDefs

/-!
# Two stopped flow lines: finitely many exceptional prime ends, one-sided

Statements only. In a component of the complement of two stopped flow lines, at every prime end outside a finite set
the chart has a limit, and either the limit is a point of the real line off both lines, or near that prime end the
component is bounded by ONE of the two lines: there is a side chart of that line whose half disk lies in the component.
Nothing is asked of the other line, which may come to the same point from the far side. The limit may be a point of the
real line which the line touches.

The components are read through a disk or a round annulus (a component around a line which has not yet met the other
line or the real line is not simply connected). A line stopped at capacity time `s` is the closure of the image of the
times up to `s`; its side charts are taken at times before `s`.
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

/-- **One boundary flow line and one interior flow line**, each stopped at any time. -/
theorem one_sided_ends_line_ray {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0∞, s ≤ ζ ω → ∀ t : ℝ,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (completedTrace (η ω) (ζ ω))
      let E := closure (η ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})
      let F := closure (A.pos '' (A.I ∩ Iic t))
      ∀ z₀ ∈ H \ (E ∪ F),
        FiniteOneSided A B (A.I ∩ Iio t)
          {r ∈ B.I | B.pos r ∈ η ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s}} E F b.changes
          (connectedComponentIn (H \ (E ∪ F)) z₀) := by
  sorry

/-- **Two boundary flow lines**, each stopped at any time. No order of the starts and angles is asked: the lines may
cross. -/
theorem one_sided_ends_two_lines {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ') :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0∞, s ≤ ζ ω → ∀ s' : ℝ≥0∞, s' ≤ ζ' ω →
      let A := boundaryPassage k θ (completedTrace (η ω) (ζ ω))
      let B := boundaryPassage k φ (completedTrace (η' ω) (ζ' ω))
      let E := closure (η ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})
      let F := closure (η' ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s'})
      ∀ z₀ ∈ H \ (E ∪ F),
        FiniteOneSided A B {r ∈ A.I | A.pos r ∈ η ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s}}
          {r ∈ B.I | B.pos r ∈ η' ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s'}} E F b.changes
          (connectedComponentIn (H \ (E ∪ F)) z₀) := by
  sorry

end IGBlueprint.PrintedIV
