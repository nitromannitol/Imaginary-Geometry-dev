import IGBlueprint.Marks
import IGBlueprint.DiskWindow
import IGBlueprint.Chordal

/-!
# IG IV, Theorem 1.7: the definitions for two lines with a common arc

The reference field of a simple arc, and what is asked of a ray which runs through the arc
(`ArcRay`): it is canonical, it traverses the arc from one end to the other, and near the given
point both sides of the arc are still exposed. The phase of the arc is a chosen branch of the
argument, so the field is determined up to a multiple of `2πχ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! ## The reference field of an arc -/

/-- The exterior map of a compact set, normalised as for a ray, at its own capacity. -/
def arcExterior (K : Set ℂ) (f : SphereMap) : Prop :=
  (∃ t : ℝ, reciprocalDisk K t f) ∧ ∀ z ∉ closure disc, f z = pole

def arcMap (K : Set ℂ) : SphereMap := Classical.epsilon (arcExterior K)

/-- The normalised Riemann map from the complement of `K` to the disk, as `jCoord` of a ray. -/
def arcCoord (K : Set ℂ) : ℂ → ℂ := localCoord (InverseOn (arcMap K) disc)

/-- The logarithm of `-g / ((z - b) g')` which vanishes at infinity; `g = arcCoord K`. -/
def arcLog (K : Set ℂ) (b : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun G => DifferentiableOn ℂ G (pt ⁻¹' unboundedComp K) ∧
    Tendsto G (cocompact ℂ) (𝓝 0) ∧
    ∀ z ∈ pt ⁻¹' unboundedComp K,
      Complex.exp (G z) = -(arcCoord K z) / ((z - b) * deriv (arcCoord K) z)

/-- `χ arg (-g / g')`, read with a branch `θ` of `arg (z - b)`. Another branch changes it by a
multiple of `2πχ`. -/
def arcField (k : ℝ) (K : Set ℂ) (b : ℂ) (θ : ℂ → ℝ) (z : ℂ) : ℝ :=
  chi k * ((arcLog K b z).im + θ z)

/-! ## A ray through the arc -/

/-- The ray `e`, moved by `q`, is canonical up to `T`, runs through the arc from `arc 0` to `arc 1`, and
near `x` shows both sides of the arc and nothing else. -/
def ArcRay (e : PlaneRay) (T : ℝ) (q : ℂ) (arc : ℝ → ℂ) (x : ℂ) (ρ : ℝ) : Prop :=
  e.canonicalTo T ∧
  (∃ u t : ℝ, u < t ∧ t ≤ T ∧ InjOn e.η (Icc u t) ∧ e.η u + q = arc 0 ∧ e.η t + q = arc 1 ∧
    (fun s => e.η s + q) '' Icc u t = arc '' Icc 0 1) ∧
  (∀ z ∈ Metric.closedBall x ρ, z - q ∈ e.trace T → z ∈ arc '' Icc 0 1) ∧
  ∀ z ∈ Metric.ball x ρ \ arc '' Icc 0 1, z - q ∈ e.exterior T

end IGBlueprint
