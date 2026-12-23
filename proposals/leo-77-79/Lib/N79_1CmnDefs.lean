import IGBlueprint.Lib.GaMarkov79
import IGBlueprint.Lib.GaLines79

/-!
# Node 79.1, piece `CutMean`: the parts

The harmonic part `u` of the field off the grown cut `J` is compared with `J.physicalMean` at the two edges of `J.window`,
each time in a chart to the unit disk which sends the edge to the circle:
* `outChart`: the inverse of the disk chart of the outer region (outer edge);
* `inChart`: the exterior chart of the stub (inner edge).
At an edge the field is only read by the countable family `ringTest k n b`. Its variance is of order `2^{-k}`, so an almost
sure limit exists for the field, and it can be carried from one law to another by absolute continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Cmn

/-- the coordinate of the outer disk: 0 inside, the outer lines on the circle -/
def outChart (M : OuterObservation) : ℂ → ℂ := localCoord (InverseOn M.diskChart disc)

/-- the exterior chart of the stub: the stub on the circle -/
def inChart (J : AnnularCut) : ℂ → ℂ := localCoord ((QLines.refRay J).j J.time)

/-- a smooth bump with support in `[1,2]` -/
def bump (t : ℝ) : ℝ := expNegInvGlue (t - 1) * expNegInvGlue (2 - t)

/-- Test number `k` of the mode `(n,b)`: it lives where `1 - ‖z‖²` is between `2^{-k}` and `2^{1-k}`, and has mass of order 1. -/
def ringTest (k n : ℕ) (b : Bool) (z : ℂ) : ℝ :=
  2 ^ k * bump (2 ^ k * (1 - ‖z‖ ^ 2)) * (if b then (z ^ n).im else (z ^ n).re)

/-- The test `ψ` of the disk, read in the window `W` through the chart `d`. -/
def pull (W : Window) (d : ℂ → ℂ) (ψ : ℂ → ℝ) : ℂ → ℝ :=
  (points W).indicator fun z => ψ (d z) * ‖deriv d z‖ ^ 2

/-- `d` sends `W` into the disk, and covers a neighbourhood of the circle. -/
structure Chart (W : Window) (d : ℂ → ℂ) : Prop where
  adm : LQGMetric.ZBAdmissible W
  diff : DifferentiableOn ℂ d (points W)
  inj : InjOn d (points W)
  maps : MapsTo d (points W) (Metric.ball 0 1)
  ring : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ d '' points W

/-- At the circle of the chart `d` the field `h` has the weak boundary values of `c`. -/
def Sees {U : Window} (h : Fld U) (W : Window) (d : ℂ → ℂ) (c : ℂ → ℝ) : Prop :=
  ∀ (n : ℕ) (b : Bool), Tendsto (fun k : ℕ => h (asTest U (pull W d (ringTest k n b))) -
    ∫ z, c z * pull W d (ringTest k n b) z) atTop (𝓝 0)

/-- `v` tends to 0, uniformly, at the circle of the chart `d`. -/
def EdgeZero (W : Window) (d : ℂ → ℂ) (v : ℂ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, ρ < 1 ∧ ∀ z ∈ points W, ρ < ‖d z‖ → |v z| < ε

/-! ### The parts -/

/-- PART 1 (Gaussian fields, no lines). The harmonic part of the field off the grown cut: the conditional means converge to a
harmonic function, and, given the field outside the grown window, the cut is known and the field in the window is a zero
boundary field with this mean. The last clause carries any almost sure property `R` into the conditional law. -/
def HarmonicPart (p : PairParameters) : Prop :=
  CutLocal p → DiscMarkov p → ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    ∃ u : Fld I.window → ℂ → ℝ,
      (∀ᵐ h ∂I.gaussian p, Harmonic (points (F h).window) (u h)) ∧
      (∀ f : Test (⊤ : Window), ∀ᵐ h ∂I.gaussian p, tsupport (f : ℂ → ℝ) ⊆ points (F h).window →
        Tendsto (fun n => ((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I (inside (F h) n)]) h)
          atTop (𝓝 (∫ z, u h z * f z))) ∧
      ∀ R : Fld I.window → Prop, (∀ᵐ h ∂I.gaussian p, R h) →
        ∀ᵐ h ∂I.gaussian p, ∃ μ : Measure (Fld I.window), IsProbabilityMeasure μ ∧
          (∀ᵐ h' ∂μ, R h' ∧ F h' = F h) ∧
          μ.map (restrictField (F h).window) = gffLaw (F h).window (u h)

/-- PART 2 (the line). At the grown cut the field has the weak boundary values of the mean of the grown cut. -/
def InnerEdge (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    ∀ᵐ h ∂I.gaussian p, Sees h (F h).window (inChart (F h)) ((F h).physicalMean p)

/-- PART 3 (Gaussian fields, one fixed window). A zero boundary field with a harmonic mean has at the circle the weak
boundary values of its mean. -/
def FieldEdge : Prop :=
  ∀ (W : Window) (d : ℂ → ℂ) (c : ℂ → ℝ), Chart W d → Harmonic (points W) c →
    ∀ᵐ h ∂gffLaw W c, Sees h W d c

/-- PART 4 (harmonic functions in a ring). Weak boundary values 0 are boundary values 0. -/
def RingZero : Prop :=
  ∀ (r : ℝ) (w : ℂ → ℝ), 0 < r → r < 1 → Harmonic {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} w →
    (∀ (n : ℕ) (b : Bool), Tendsto (fun k : ℕ => ∫ z, w z * ringTest k n b z) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, ρ < 1 ∧ ∀ z : ℂ, ρ < ‖z‖ → ‖z‖ < 1 → |w z| < ε

/-- PART 5 (geometry of the outer edge). Two cuts with the same outer lines have the same boundary values there. -/
def OuterEdge (p : PairParameters) : Prop :=
  ∀ I J : AnnularCut, I.marked → J.marked → J.outer = I.outer → J.window ≤ I.window →
    EdgeZero J.window (outChart J.outer) fun z => I.physicalMean p z - J.physicalMean p z

end IGBlueprint.Lib.N79_1Cmn
