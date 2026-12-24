import IGBlueprint.Lib.PrintedP4OneSidedDefs
import IGBlueprint.Lib.PrintedP4OSContact
import IGBlueprint.Lib.P4K3Cover

/-! IG IV, P4: the one-sided finiteness for several stopped flow lines, read at one boundary continuum at a time.

`p` boundary flow lines and `q` interior flow lines of one field, each stopped at an arbitrary time. Let `V` be a
component of the half plane off all the traces, and `K` a component of the union of the traces and the real line which
meets the closure of `V`. The component `W` of the complement of `K` which holds `V` is a disc, or a punctured disc if
`K` is bounded and `W` is not. For every conformal map `g` from the disc or the punctured disc onto `W`: off finitely
many points `q` of the unit circle, `g` has a limit at `q`, maps a half neighbourhood of `q` into `V`, and there it is
either on the real line away from the traces and the jump points, or covered by a side chart of one of the lines, in which the point of the chart at `g ζ` tends to its centre
(`ChartInAt`).
The two-line form `FiniteOneSided` of `PrintedP4OneSided` keeps `ChartIn`: no proof uses boundary limits through it.

Every pair of boundary lines has a narrow angle gap (`NarrowGap`): the angle at the right start minus the angle at
the left start is less than π.  Above π two such lines may cross infinitely often near a point of the real line, and
nothing is claimed there.

The proof is `one_sided_ends_many_of_cover` (`PrintedP4OSContact`) with `cover_shared` (`P4K3Cover`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.PrintedIV

open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N62_8Fin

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
            (connectedComponentIn (connectedComponentIn (U ∪ range Complex.ofReal) a)ᶜ z₀) :=
  OneSidedContact.one_sided_ends_many_of_cover IGBlueprint.Lib.P4K3.cover_shared P k hk b hb h hh hlaw x φ hgap z θ
    η ζ γ hη hγ

end IGBlueprint.PrintedIV
