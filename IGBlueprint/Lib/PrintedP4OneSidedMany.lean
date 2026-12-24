import IGBlueprint.Lib.PrintedP4NarrowGap
import IGBlueprint.Lib.PrintedP4OneSided

/-! IG IV, P4: the one-sided finiteness for several stopped flow lines, read at one boundary continuum at a time.

`p` boundary flow lines and `q` interior flow lines of one field, each stopped at an arbitrary time. Let `V` be a
component of the half plane off all the traces, and `K` a component of the union of the traces and the real line which
meets the closure of `V`. The component `W` of the complement of `K` which holds `V` is a disc, or a punctured disc if
`K` is bounded and `W` is not. For every conformal map `g` from the disc or the punctured disc onto `W`: off finitely
many points `q` of the unit circle, `g` has a limit at `q`, maps a half neighbourhood of `q` into `V`, and there it is
either on the real line away from the traces and the jump points, or covered by a side chart of one of the lines, in which the point of the chart at `g ζ` tends to its centre
(`ChartAt`).
The two-line form `FiniteOneSided` of `PrintedP4OneSided` keeps `ChartIn`: no proof uses boundary limits through it.

Every pair of boundary lines has a narrow angle gap (`NarrowGap`): the angle at the right start minus the angle at
the left start is less than π.  Above π two such lines may cross infinitely often near a point of the real line, and
nothing is claimed there.

Statement only; proof to follow. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.PrintedIV

open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N62_8Fin

/-- A side chart as in `ChartIn`, in which the point of the chart at `g ζ` tends to the centre as `ζ` tends to `ξ`
in `D`. -/
def ChartAt (c : Passage) (T : Set ℝ) (V : Set ℂ) (g : ℂ → ℂ) (D : Set ℂ) (ξ p : ℂ) (W : Set ℂ) : Prop :=
  ∃ e r₀ r Φ L α ρ, SideChart c e r₀ r Φ L α ρ ∧ MapsTo Φ (halfDisk r) V ∧ r₀ ∈ T ∧ c.pos r₀ = p ∧
    W ⊆ Φ '' halfDisk r ∧ Tendsto (fun ζ => Function.invFunOn Φ (halfDisk r) (g ζ)) (𝓝[D] ξ) (𝓝 0)

/-- Off finitely many points of the unit circle, a conformal map onto `W` runs into `V` and ends on the real line away
from `E` and `J`, or on one side of one passage. -/
def CollarOneSided {p q : ℕ} (A : Fin q → Passage) (TA : Fin q → Set ℝ) (B : Fin p → Passage) (TB : Fin p → Set ℝ)
    (E : Set ℂ) (J : Finset ℝ) (V W : Set ℂ) : Prop :=
  ∀ D : Set ℂ, D = ball 0 1 ∨ D = ball 0 1 \ {0} → ∀ g : ℂ → ℂ, IsConformalBijection g D W →
    ∃ Q : Set ℂ, Q.Finite ∧ ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ∉ Q → ∃ w : ℂ, Tendsto g (𝓝[D] ξ) (𝓝 w) ∧
      ∃ δ > 0, g '' (D ∩ ball ξ δ) ⊆ V ∧
        ((∃ y : ℝ, w = y ∧ w ∉ E ∧ y ∉ J) ∨
          (∃ j, ChartAt (A j) (TA j) V g D ξ w (g '' (D ∩ ball ξ δ))) ∨
          ∃ i, ChartAt (B i) (TB i) V g D ξ w (g '' (D ∩ ball ξ δ)))

/-- **One-sided finiteness for several lines**, at one boundary continuum. -/
theorem one_sided_ends_many {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (hgap : ∀ i i', NarrowGap (x i) (x i') (φ i) (φ i')) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ j, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z j) (θ j) h (γ j)) :
    ∀ᵐ ω ∂P, ∀ s : Fin p → ℝ≥0∞, (∀ i, s i ≤ ζ i ω) → ∀ t : Fin q → ℝ,
      let A := fun j => Passage.ray hWin (z j) (γ j ω) k (θ j)
      let B := fun i => boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
      let U := (⋃ i, closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i})) ∪
        ⋃ j, closure ((A j).pos '' ((A j).I ∩ Iic (t j)))
      ∀ z₀ ∈ H \ U,
        let V := connectedComponentIn (H \ U) z₀
        ∀ a ∈ closure V ∩ (U ∪ range Complex.ofReal),
          CollarOneSided A (fun j => (A j).I ∩ Iio (t j)) B
            (fun i => {r ∈ (B i).I | (B i).pos r ∈ η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s i}}) U b.changes V
            (connectedComponentIn (connectedComponentIn (U ∪ range Complex.ofReal) a)ᶜ z₀) := by
  sorry

end IGBlueprint.PrintedIV
