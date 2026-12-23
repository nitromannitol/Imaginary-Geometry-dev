import IGBlueprint.Lib.N79_1RulLevPts
import IGBlueprint.Lib.N79_1RulLawPts

/-!
# Node 79.1, `RailStepOf` for both lines and `SureStep`: the parts

`A` is the held line, `s = !second` its number, `M` the harmonic mean of the field off `A` (`LocalMean`), and `g = hvalue (M h)`.
A chart on one side of `A` which fits the secants of `A` reads `g` at the line as `level p s e + 2πχn` with a whole number `n`.

* `RayStep`: near a time in the open strip there is ONE such `n` for both sides (rays from rational points).
* `LaunchStep`: near a time on the inner edge there is one such `n`, and near time 0 it is 0 (edge lines).
* `ShowStep`: every time interval has a chart on one side of the line. So `n` does not change along the line, and it is 0.
* `EdgeZero`, `GrowZero`: `g` minus the old mean tends to 0 at the two edges, and grows at most like a logarithm.
* `NullStep`: a harmonic function off the line which tends to 0 at the line and at the edges, with that growth, is 0.

The whole number is carried by the mean `M`, not by a ray: given a ray alone it is random.
Assembly: `N79_1RulRaiFit`, `N79_1RulRaiRun`, `N79_1RulRaiSur`, `N79_1RulRaiLaw`, `N79_1RulRaiTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rai

open IGBlueprint IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law

/-- The physical point of a point of the strip. -/
def look (I : AnnularCut) (w : ℂ) : ℂ := value (I.logPoint w)

/-- The strip without all lifts of the line. -/
def clear (I : AnnularCut) (A : Curve) : Set ℂ := {w ∈ I.openStrip | look I w ∈ points (off I A)}

/-- A function of the window, read in the strip as the mean of the angular field. -/
def turned (p : PairParameters) (I : AnnularCut) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  g (look I w) - AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w

/-- A chart of a half disk on the side `e` of the line, over the times in `(u,v)`. On the left side the chart runs with the line, on the
right side against it. -/
def Bank (I : AnnularCut) (A : Curve) (e : Side) (u v r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ ContinuousOn f (closure (halfDisk r)) ∧ InjOn f (closure (halfDisk r)) ∧ DifferentiableOn ℂ f (halfDisk r) ∧
    MapsTo f (halfDisk r) (clear I A) ∧
    (∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo u v, f (x : ℝ) = value (A.run s)) ∧
    ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      f (x : ℝ) = value (A.run s) → f (y : ℝ) = value (A.run t) → e.select (s < t) (t < s)

/-- `T` is the argument of the divided differences of the chart, `a` its value on the diagonal, and `T` agrees with the argument of the
secants of the line, turned by `π` where the chart runs against the line. -/
def Fit (I : AnnularCut) (A : Curve) (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ) : Prop :=
  PairLift (closure (halfDisk r)) f T ∧ (∀ z ∈ halfDisk r, Tendsto (T z) (𝓝[≠] z) (𝓝 (a z))) ∧
    ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      f (x : ℝ) = value (A.run s) → f (y : ℝ) = value (A.run t) → s < t →
        logSecants univ (I.extendedLine A).pos s t = T (x : ℝ) (y : ℝ) + e.select 0 π

/-- The height of the field on the side `e` of a line of number `s`. -/
def level (p : PairParameters) (s : Bool) (e : Side) : ℝ := e.select (-lam p.q) (lam p.q) - (if s then p.d else 0)

/-- On both sides of the line, over the times in `(u,v)`, the function `g` has the heights of the line, moved by `n` whole turns. -/
def Level (p : PairParameters) (I : AnnularCut) (s : Bool) (A : Curve) (g : ℂ → ℝ) (u v : ℝ) (n : ℤ) : Prop :=
  ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Bank I A e u v r f → Fit I A e r f T a →
    Tendsto (fun w => turned p I g (f w) - chi p.q * a w) (𝓝[H] (0 : ℂ)) (𝓝 (level p s e + chi p.q * (fullTurn * n)))

/-- `T` holds almost surely for the line and the mean off the line, for every event `E` and every version `M` of the mean. -/
def InMean (T : (p : PairParameters) → AnnularCut → Bool → Curve → (ℂ → ℝ) → Prop) : Prop :=
  InAll fun p I second => ∀ E : Set Curve, MeasurableSet E → ∀ M : Fld I.window → Fld I.window,
    LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenOff I second E (line p I second h)) M →
      ∀ᵐ h ∂I.gaussian p, line p I second h ∈ E → line p I second h ∈ Law.lands I second →
        T p I second (line p I second h) (hvalue (M h))

/-! ### The open parts -/

/-- **Rays.** Near a time in the open strip the line is a piece of a ray, so its two sides have the heights of a flow line, up to one
number of whole turns. -/
def RayStep : Prop := InMean fun p I second A g => ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
  ∃ (u v : ℝ) (n : ℤ), 0 ≤ u ∧ u < t ∧ t < v ∧ v ≤ 1 ∧ Level p I (!second) A g u v n

/-- **Edge lines.** The same near a time on the inner edge. Near time 0 the number is 0: the line starts at its own mark, with the data
of the edge. -/
def LaunchStep : Prop := InMean fun p I second A g =>
  (∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ Level p I (!second) A g 0 v 0) ∧
  ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.base →
    ∃ (u v : ℝ) (n : ℤ), 0 ≤ u ∧ u < t ∧ t < v ∧ v ≤ 1 ∧ Level p I (!second) A g u v n

/-- **Free sides.** In every time interval there is a time at which one side of the line has a chart: the line has no arc on the inner
edge and shares no arc with its other lifts. -/
def ShowStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
  ∃ (e : Side) (r : ℝ) (f : ℂ → ℂ), Bank I (line p I second h) e u v r f

/-- `g` has the values of the old mean at every point of the two edges which is not on a lift of the line. -/
def AtEdge (p : PairParameters) (I : AnnularCut) (A : Curve) (g : ℂ → ℝ) : Prop :=
  ∀ w₀ : ℂ, (w₀.re = 0 ∨ w₀.re = I.modulus) → (∀ j : ℤ, pt (deck j w₀) ∉ A.trace) →
    Tendsto (fun w => g (look I w) - I.physicalMean p (look I w)) (𝓝[I.openStrip] w₀) (𝓝 0)

/-- `u` grows at most like the logarithm of the distance to the line and the edges. -/
def Slow (I : AnnularCut) (A : Curve) (u : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ w ∈ clear I A, |u (look I w)| ≤ C * (1 + |Real.log (Metric.infDist w (clear I A)ᶜ)|)

/-- **Edges.** -/
def EdgeZero : Prop := InMean fun p I _ A g => AtEdge p I A g

/-- **Growth.** -/
def GrowZero : Prop := InMean fun p I _ A g => Slow I A (fun z => g z - I.physicalMean p z)

/-- **Uniqueness.** Plane geometry of the held line and its lifts, no field. -/
def NullStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, let A := line p I second h
  ∀ u : ℂ → ℝ, Harmonic (points (off I A)) u →
    (∀ (e : Side) (r : ℝ) (f : ℂ → ℂ), Bank I A e 0 1 r f → Tendsto (fun w => u (look I (f w))) (𝓝[H] (0 : ℂ)) (𝓝 0)) →
    (∀ w₀ : ℂ, (w₀.re = 0 ∨ w₀.re = I.modulus) → (∀ j : ℤ, pt (deck j w₀) ∉ A.trace) →
      Tendsto (fun w => u (look I w)) (𝓝[I.openStrip] w₀) (𝓝 0)) →
    Slow I A u → ∀ z ∈ points (off I A), u z = 0

/-- What the parts give for one line: these properties fix `g`. -/
def Right (p : PairParameters) (I : AnnularCut) (second : Bool) (A : Curve) (g : ℂ → ℝ) : Prop :=
  Harmonic (points (off I A)) g ∧ Level p I (!second) A g 0 1 0 ∧ AtEdge p I A g ∧ Slow I A (fun z => g z - I.physicalMean p z)

end IGBlueprint.Lib.N79_1Rul.Rai
