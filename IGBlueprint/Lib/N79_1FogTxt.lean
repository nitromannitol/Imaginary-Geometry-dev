import IGBlueprint.Lib.N79_1FogOne
import IGBlueprint.Lib.N79_1FofTxt

/-!
# Node 79.1, second line: the open parts of `ForeGapStep`

One sample `k` of the whole-plane field mod `r`. The first line `one` is the ray of the angle 0 of `k`, stopped at the capacity time 1. The second line `two`
is the ray of the angle 0 of `k + d`. The outside of the stopped first line is read in the unit disc by `chart`, turned so that the last closing
point of the stub is at `cis v`; the tip of the stub is then at `cis (v + gap)`.

* `ForePathStep`: read in the disc, the second line is a radial path of the word `fore p v gap` (no field).
* `ForeFieldStep`: the field `k + d`, read in the disc, has the conditional laws of the disk kernel of this word, given the gap and the past of the path.
* `ForeRunStep`: the path follows the rays of the field of the disc.

`N79_1FogTop` proves `ForeGapStep` from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fog

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1FollowedTransfer

/-- The seed of the lines of the pair (`QLines.planeSeed`). -/
def ps (p : PairParameters) : Seed := ⟨p.q, p.ρ, 0⟩

/-- The plane field mod `r`. -/
abbrev Smp (p : PairParameters) := WPField (ps p).r

variable (p : PairParameters) (v : ℝ) (k : Smp p)

/-- The first line. -/
def one : PlaneRay := planeVersion (ps p) k

/-- The second line: the ray of the raised field. -/
def two : PlaneRay := planeVersion (ps p) (k.raise p.d)

/-- The angle from the last closing point of the stub to its tip. -/
def gap : ℝ := (one p k).X 1

/-- The turn of the chart of the stub which puts the last closing point to `v`. -/
def rot : ℝ := (one p k).v 1 - v

/-- The turned chart from the unit disc to the outside of the stub. -/
def chart (u : ℂ) : ℂ := localCoord ((one p k).inv 1) (cis (rot p v k) * u)

/-- The word of the second line for the gap `x`. -/
def fore (x : ℝ) : CircleWord := forceWord (v + x) v p.right p.left

/-- The constant of the field of the disc. -/
def cst : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2 + p.d

/-- `Y` is the second line read in the disc: a path of the word of the gap, which the chart carries to the second line up to a change of the clock.
At the times when the second line touches the stub, or the disc's centre, nothing is asked. -/
structure Carries (Y : Radial) : Prop where
  mem : gap p k ∈ Ioo 0 (2 * π)
  marked : Marked Y (fore p v (gap p k))
  gen : ∀ t, diskGenerated Y.W t
  line : ∃ T : ℝ≥0 → ℝ, ContinuousOn T (Ioi 0) ∧ StrictMonoOn T (Ioi 0) ∧
    ∀ t : ℝ≥0, 0 < t → radialTip Y.W t ∈ D \ {0} → chart p v k (radialTip Y.W t) = (two p k).η (T t)

/-- `φ` is the raised field read in the disc. The field `φ₀` of the disc before the turn is that of 21.2 for the first line, raised by `d`;
the turn by `c` adds `c r / 2π`, as the whole turns do. -/
def Matches (φ : DiskField) : Prop :=
  ∃ φ₀ : DiskField, φ = pullAdd dWin (fun u => cis (rot p v k) * u) (fun _ => rot p v k * (ps p).r / (2 * π)) φ₀ ∧
    reduceField (ps p).r (restrictField punctured φ₀) = (one p k).rechart (ps p) 1 (k.raise p.d)

/-- The triple of the gap, the path and the field. -/
def trip (Y : Smp p → Radial) (φ : Smp p → DiskField) (k : Smp p) : ℝ × DiskPair := (gap p k, (Y k, φ k))

/-- **Open part 1: the path.** -/
def ForePathStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ v : ℝ, ∃ Y : Smp p → Radial, Measurable Y ∧ ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)

/-- **Open part 2: the field given the gap and the past of the path.** -/
def ForeFieldStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial), Measurable Y → (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) →
    ∃ φ : Smp p → DiskField, Measurable φ ∧ (∀ᵐ k ∂wpField (ps p).r, Matches p v k (φ k)) ∧
      ∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t

/-- **Open part 3: the path follows the rays of the field.** -/
def ForeRunStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial) (φ : Smp p → DiskField), Measurable Y → Measurable φ →
    (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) → (∀ᵐ k ∂wpField (ps p).r, Matches p v k (φ k)) →
    (∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t) →
    ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
      ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → radialTip (Y k).W t ∈ Ω →
        Clause p.q ((fore p v (gap p k)).strength p.q) Ω Z (Y k).W (φ k) t

end IGBlueprint.Lib.N79_1Fog
