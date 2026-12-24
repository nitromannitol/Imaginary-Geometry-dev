import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.DiskMean
import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.PrintedP8eSample
import IGBlueprint.Lib.PrintedP8eIdle

/-!
# IG IV, Theorem 1.7 (arXiv 1302.4738), last sentence: the conditional law when the second line is a segment of
the boundary

The sentence says three things for a segment of the boundary in place of the second line: the rule at the hit;
the line which arrives ends there in the crossing and merging cases (the print names the second line, but it is
the arriving one which stops, since the other is the boundary); and the conditional law.

The whole sentence is in two places. The rule at the hit and the ending of the arriving line are in
`Lib/PrintedWall.lean` (branch `team/p4-wall`, commit 5617ee483) and are not repeated here:
* `wall_rule_boundary`, for a line from the real line: at a hit, the height difference lies in
  `(-π χ, 2 λ - π χ)`, and it is at most `0` exactly if the time of the hit is the lifetime (the line ends there);
* `wall_range_interior`, for a line from inside: at a landing the height difference lies in the same range;
* `wall_rule_interior`, for a line from inside, in a collar at the boundary: if the height difference is at most
  `0` the line cannot go on, and if it is positive it can. The ray ends at its first landing by its definition,
  so its law there is the law given the whole ray.

The conditional law is the statement here.

What was not typed is the law for a line from the real line at the time of the hit. The coupling of IG I gives
it at stopping times before the lifetime, and outside the hull. In the crossing and merging cases the time of
the hit is the lifetime, and a hit cuts off parts of the half-plane which the hull contains. So the statement
below is for every stopping time of the line, the lifetime included, and for every part of the complement of the
trace. The first hit of a segment is such a time.

The domain is the upper half-plane with piecewise constant boundary data.

For a line from inside, the law given the whole ray is that of the complete lines: `complete_lines` in
`Lib/PrintedP7.lean` and `complete_lines_outer` in `Lib/PrintedP7Outer.lean`.

## The proof

If both first moves of the line are possible, the line is a signed coupling of its word
(`PrintedP8eStage`). The stop `min τ ζ` is a stopping time of the recorded driving paths, the mean at
the stop is read from the stopped line and the field given it is Gaussian off the trace
(`PrintedP8eLaw`, `PrintedP8eMean`). The heights on the banks are those at rational times before the
stop, carried over to the stop by an odd reflection of the difference of the two means, with the
means bounded at the banks (`PrintedP8eTime`, `PrintedP8eBank`, `PrintedP8eBanked`). At real points
the difference with the mean without observation is odd (`PrintedP8eLimits`). If a first move is
impossible the lifetime is zero (`PrintedP8eHeights`, `PrintedP8eIdle`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV.Segment

/-- `Banked`, asked only of the side charts whose half disk lies in `V`. The same words as
`IGBlueprint.PrintedIV.BankedIn`, which is to be used where that module is in the tree. -/
def BankedIn (k : ℝ) {U : Window} (h : Fld U) (c : Passage) (V : Set ℂ) (τ : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart c σ τ r Φ L α ρ → MapsTo Φ (halfDisk r) V →
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y →
      boundaryValue (coordField (hCap r') Φ α (chi k) h) (Ioo (-r') r') (bankHeight k c σ L ρ x y)

/-- **The field given a flow line from the real line up to a stopping time.** Given the line up to the stopping
time `τ`, or up to its lifetime if that comes first, the field is that of a GFF off the trace so far: the mean
`M` is harmonic there, has the flow line values on both sides of the trace before the end, and has the boundary
data of the field on the real line off the trace. -/
theorem boundary_line_law_stopped {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (X : Ω → Curve) (hXm : AEMeasurable X P) (hX : ∀ᵐ ω ∂P, X ω = completedTrace (η ω) (ζ ω))
    (τ : Ω → ℝ≥0∞)
    (hτ : ∀ t : ℝ≥0, MeasurableSet[readSigma P (fun ω => fun s : Iic t => η ω s)] {ω | τ ω ≤ t}) :
    let last : Ω → ℝ≥0∞ := fun ω => min (τ ω) (ζ ω)
    let stop : Ω → ℝ≥0 → ℂ := fun ω s => η ω (min (s : ℝ≥0∞) (last ω)).toNNReal
    let seg : Ω → Set ℂ := fun ω => closure (range (stop ω))
    let rest : Ω → Set ℂ := fun ω => H \ seg ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P (fun ω => (stop ω, last ω))) h M rest ∧
      ∀ᵐ ω ∂P,
        let B := boundaryPassage k θ (X ω)
        (∀ r ∈ B.I, B.pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < last ω} →
          BankedIn k (M ω) B (rest ω) r) ∧
        (∀ y : ℝ, (y : ℂ) ∉ seg ω → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) := by
  by_cases hw : (b.word k x θ).ready
  · exact sample_ready hk hb hh hlaw hη X hX τ hτ hw
  · obtain ⟨M, h1, h2, h3⟩ := sample_idle hk hb hh hlaw hη τ hw
    intro last stop seg rest
    refine ⟨M, h1, h2, h3.mono fun ω h => ?_⟩
    exact ⟨fun r _ ⟨t, ht, _⟩ => absurd ht (h.1 t), h.2⟩

end IGBlueprint.PrintedIV.Segment
