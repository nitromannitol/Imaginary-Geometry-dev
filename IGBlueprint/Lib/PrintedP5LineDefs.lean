import IGBlueprint.S29Off
import IGBlueprint.S29PhaseData
import IGBlueprint.CompactExits
import IGBlueprint.RadialMarkov
import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.PrintedP5Defs

/-!
# IG IV, Theorem 1.7, last part: the words about a line

The definitions used by the statements about lines stopped at a stopping time and about two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! ## Stopping a line. Its clock is its size, which does not use a chosen parametrisation. -/

/-- The first time at which the line has size `s`. -/
def offTime (a : OffRay) (s : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ a.size t = s}

/-- The line stopped at size `s`, in logarithmic coordinates. -/
def offStopped (a : OffRay) (s : ℝ) : Curve := a.liftedPart (offTime a s)

/-- What is known of a line when its size has reached `s`. With `s` large this is the whole line. -/
def offPast (a : OffRay) (s : ℝ) : ℚ → Option Curve :=
  fun q => if (q : ℝ) ≤ s then a.sample q else none

/-- The points of the plane on a stopped line recorded in logarithmic coordinates. -/
def offSet (c : Curve) : Set ℂ := Complex.exp '' c.finiteTrace

/-- The closure of the points on a whole line, read from its record. -/
def offWhole (R : ℚ → Option Curve) : Set ℂ :=
  closure (⋃ q : ℚ, ⋃ c ∈ R q, offSet c)

/-- The points on a stopped line; none if the line has not moved. -/
def offHit (c : Curve) : Set ℂ := if c.Nontrivial then offSet c else ∅

/-- The values which the constant on a line can take in the whole plane: the closed group made by
`P = 2πχ` and `r`. For `α = 0` it is `Pℤ`. -/
def offPhases (p : Seed) : Set ℝ :=
  closure {y | ∃ j k : ℤ, y = j * period p.q + k * p.r}

/-- `M` is harmonic off the lines `K`, and in a proper domain it has the data `m` at the part of the
outer boundary away from `K`, in the energy sense of `SurveyRun.prescriptions`. -/
def offOuter (U : Window) (m : ℂ → ℝ) (K : Set ℂ) (M : Fld U) : Prop :=
  HarmonicDist M (points U \ K) ∧
    (U ≠ ⊤ → ∀ g : ℂ → ℝ, smooth g →
      (HasCompactSupport g ∨ HasCompactSupport (fun z => 1 - g z)) →
      (∃ V : Set ℂ, IsOpen V ∧ closure K ⊆ V ∧ EqOn g (fun _ => 1) V) →
      dirichletMember (win (points U \ K)) (fun z => (1 - g z) * (hvalue M z - m z)))

/-- Across the arc of the line `a` over the times `[s, r]`, `M` minus the values of the ray `E` (with
the continued logarithm `G` and the constant `d`) is odd. `K` is the union of the lines. -/
def offArc {U : Window} (p : Seed) (a : OffRay) (s r : ℝ) (E : PlaneRay) (T d : ℝ) (K : Set ℂ)
    (M : Fld U) : Prop :=
  ∀ (f G : ℂ → ℂ) (R : ℝ), 0 < R →
    ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
    DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points U \ K) →
    ContinuousOn G (closure (halfDisk R)) →
    (∀ z ∈ closure (halfDisk R), Complex.exp (G z) = f z) →
    (∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = a.u t) →
    ∀ ρ ∈ Ioo 0 R, oddAcross ρ (fun z => hvalue M (f z) -
      (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s) + p.A * (G z).im + p.b * (G z).re + d))

/-- The flow line values on every simple arc of the line `a` within the times `J`. -/
def offLine {U : Window} (p : Seed) (a : OffRay) (J : Set ℝ) (v c : ℝ) (K : Set ℂ)
    (M : Fld U) : Prop :=
  ∀ s r : ℝ, s < r → Icc s r ⊆ J → InjOn a.pos (Icc s r) →
    ∃ (E : PlaneRay) (T : ℝ) (n : ℤ),
      E.canonicalTo T ∧ E.hasBanks (Seed.flow p.q 0 0) T ∧
      E.prefixTo T = (a.piece s r).map (translate (-a.pos s)) ∧
      offArc p a s r E T (c + n * period p.q - v) K M

end IGBlueprint
