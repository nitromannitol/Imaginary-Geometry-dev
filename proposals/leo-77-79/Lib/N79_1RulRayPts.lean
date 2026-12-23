import IGBlueprint.Lib.N79_1RulRaySte
import IGBlueprint.Lib.N79_1RulRaiPts

/-!
# `RayStep`: the parts

* `CarryStep` (`N79_1RulRaySte`): two means of one field have the same values at a common wall, seen from a common side.
* `SidesStep`: for each ray from a rational point there is a mean off the ray, and it has the heights of a flow line on both sides.
* `PickStep`: at each time in the open strip the line runs along a ray from a rational point which does not come back to the line there.

Assembly: `N79_1RulRayDet` (one line and one ray, no probability) and `N79_1RulRayTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Ray

open IGBlueprint IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai

/-- The rational data of a ray in the clause `follows`: center, seed, and the three radii. -/
abbrev Data := (ℚ × ℚ) × (ℚ × ℚ) × ℚ × ℚ × ℚ

namespace Data

def c (D : Data) : ℂ := (D.1.1 : ℂ) + (D.1.2 : ℂ) * Complex.I
def z (D : Data) : ℂ := (D.2.1.1 : ℂ) + (D.2.1.2 : ℂ) * Complex.I
def δ (D : Data) : ℝ := (D.2.2.1 : ℝ)
def η (D : Data) : ℝ := (D.2.2.2.1 : ℝ)
def ε (D : Data) : ℝ := (D.2.2.2.2 : ℝ)

/-- The conditions of the clause `follows`. -/
def ok (I : AnnularCut) (D : Data) : Prop :=
  D.δ < D.η ∧ D.η < D.ε ∧ 2 * D.ε < π ∧ D.z ∈ Metric.ball D.c D.δ ∧ Metric.ball D.c D.ε ⊆ I.openStrip

def ray (p : PairParameters) (I : AnnularCut) (s : Bool) (D : Data) (h : Fld I.window) : Curve :=
  I.localRay p s (win (Metric.ball D.c D.δ)) (win (Metric.ball D.c D.η)) (win (Metric.ball D.c D.ε)) D.z h

end Data

/-- `Bank` for a ray `R`, which may touch itself: only the times in `(a,b)` are read. -/
def Rim (I : AnnularCut) (R : Curve) (e : Side) (a b r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ ContinuousOn f (closure (halfDisk r)) ∧ InjOn f (closure (halfDisk r)) ∧ DifferentiableOn ℂ f (halfDisk r) ∧
    MapsTo f (halfDisk r) (clear I R) ∧
    (∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo a b, f (x : ℝ) = value (R.run s)) ∧
    ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      f (x : ℝ) = value (R.run s) → f (y : ℝ) = value (R.run t) → e.select (s < t) (t < s)

/-- `Fit` for a ray, with the turn `S` of its secants over the times in `(a,b)`. -/
def Turns (R : Curve) (e : Side) (a b r : ℝ) (f : ℂ → ℂ) (S : ℝ → ℝ → ℝ) (T : ℂ → ℂ → ℝ) (α : ℂ → ℝ) : Prop :=
  PairLift (closure (halfDisk r)) f T ∧ (∀ z ∈ halfDisk r, Tendsto (T z) (𝓝[≠] z) (𝓝 (α z))) ∧
    ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      f (x : ℝ) = value (R.run s) → f (y : ℝ) = value (R.run t) → s < t → S s t = T (x : ℝ) (y : ℝ) + e.select 0 π

/-- **The two sides of a ray.** Over each open interval of times on which the ray is injective there is one turn `S` of its secants with which
`g` has the heights of a flow line, on both sides. The whole number of the field is contained in `S`. -/
def Sides (p : PairParameters) (I : AnnularCut) (s : Bool) (R : Curve) (g : ℂ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → InjOn (fun t => value (R.run t)) (Ioo a b) →
    ∃ S : ℝ → ℝ → ℝ, liftedSecants (Ioo a b) (fun t => value (R.run t)) S ∧
      ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (α : ℂ → ℝ), Rim I R e a b r f → Turns R e a b r f S T α →
        Tendsto (fun w => turned p I g (f w) - chi p.q * α w) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p s e))

/-- Over the times in `(u,v)` the line `A` runs along `R` in the clock `τ`, and `R` is at a lift of such a point of `A` only then. -/
def Along (I : AnnularCut) (A R : Curve) (u v : ℝ) (τ : ℝ → ℝ) : Prop :=
  R.trace ⊆ I.strip ∧ ContinuousOn τ (Ioo u v) ∧ StrictMonoOn τ (Ioo u v) ∧
    (∀ s ∈ Ioo u v, τ s ∈ Ioo (0 : ℝ) 1 ∧ A.run s = R.run (τ s)) ∧
    ∀ s ∈ Ioo u v, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, value (R.run t) = deck j (value (A.run s)) → t = τ s

/-! ### The open parts -/

/-- **Rays.** The mean off a ray from a rational point, given the ray and more, has the heights of a flow line. One ray at a time, no line. -/
def SidesStep : Prop := InAll fun p I second => ∀ D : Data, D.ok I → ∃ N : Fld I.window → Fld I.window,
  Splits (bg p I) (I.gaussian p) (fun h => h) (fun h => off I (D.ray p I (!second) h)) N ∧
    ∀ᵐ h ∂I.gaussian p, Sides p I (!second) (D.ray p I (!second) h) (hvalue (N h))

/-- **The choice of the ray.** No mean, no heights. -/
def PickStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, let A := line p I second h
  ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip → ∃ D : Data, D.ok I ∧ ∃ (u v : ℝ) (τ : ℝ → ℝ),
    0 ≤ u ∧ u < t ∧ t < v ∧ v ≤ 1 ∧ Along I A (D.ray p I (!second) h) u v τ

end IGBlueprint.Lib.N79_1Rul.Ray
