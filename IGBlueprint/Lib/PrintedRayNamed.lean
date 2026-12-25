import IGBlueprint.Lib.PrintedP5S6aClaim
import IGBlueprint.Lenses

/-!
# IG IV: what is left for the bank values of a line and of one of its arcs

Statements only. The one-ray lemma `ray_sides` gives the two side values of a ray on an arc with an integer `m`
which depends on the branch of the argument. Here the branch is read from the ray itself, and the integer is then
the same for every ray.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

/-- The logarithm of `(z - b) / z` on the unbounded complement of `K` which vanishes at infinity. -/
def lineLog (K : Set ℂ) (b : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun G => DifferentiableOn ℂ G (pt ⁻¹' unboundedComp K) ∧
    Tendsto G (cocompact ℂ) (𝓝 0) ∧ ∀ z ∈ pt ⁻¹' unboundedComp K, Complex.exp (G z) = (z - b) / z

/-- **The angle of a traced point is the lifted argument of the ray.** At a preimage on the circle of a point
of a simple fresh stretch, the logarithm of the chart which vanishes at the centre, less the angle, is the
imaginary part of the lifted logarithm of the ray. -/
def TipAngleStmt : Prop :=
  ∀ {arc : ℝ → ℂ} {x : ℂ} {ρ : ℝ} (_ : 0 < ρ) {e : PlaneRay} {T : ℝ} {q : ℂ} (_ : ArcRay e T q arc x ρ)
    (u t₀ : ℝ) (_ : u < t₀) (_ : t₀ < T) (_ : InjOn e.η (Icc u T)) (_ : Disjoint (e.η '' Ioc u T) (e.trace u))
    (_ : ∀ t ≤ T, e.η t ≠ 0) (_ : ContinuousOn e.tipLog (Iic T)) (_ : e.η t₀ + q = x)
    (N : ℂ → ℂ) (_ : DifferentiableOn ℂ N (ball 0 1)) (_ : N 0 = 0)
    (_ : ∀ v ∈ (IGBlueprint.Lib.N21_3.puncDisc : Set ℂ), Complex.exp (N v) = v * F (e.trace T) v / Real.exp T)
    (r : ℝ) (_ : r ∈ Ioo (-(e.U T + e.X T)) (-(e.U T + e.X T) + 2 * π)) (_ : F (e.trace T) (cis r) = e.η t₀),
    (cN N (cis r)).im - r = (e.tipLog t₀).im

/-- **One ray, the integer named.** With the branch of the argument which the ray carries, the integer of the
two side values is the same for every ray and arc. The argument of `η t₀ - η u` is read as that of `η t₀`
from the lifted logarithm of the ray, plus that of `(z - η u) / z` continued from infinity. The line is asked
to be simple and fresh from `u` up to the clock `T`. -/
def RaySidesNamedStmt : Prop :=
  ∀ (k : ℝ), 0 < k → ∀ {arc : ℝ → ℂ} (_ : ArcData arc) {τ₀ : ℝ} (_ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (P : SidePts arc τ₀) {ρ : ℝ} (_ : 0 < ρ) (_ : arc 0 ∉ closedBall (arc τ₀) ρ)
    (_ : arc 1 ∉ closedBall (arc τ₀) ρ) {θ : ℂ → ℝ} (_ : ContinuousOn θ (ball (arc τ₀) ρ))
    (_ : ∀ z ∈ ball (arc τ₀) ρ, ArgOf (θ z) (z - arc 0))
    {e : PlaneRay} {T : ℝ} {q : ℂ} (_ : ArcRay e T q arc (arc τ₀) ρ)
    (u t t₀ : ℝ) (_ : u < t₀) (_ : t₀ < t) (_ : t ≤ T) (_ : InjOn e.η (Icc u T))
    (_ : Disjoint (e.η '' Ioc u T) (e.trace u)) (_ : ∀ s ≤ T, e.η s ≠ 0) (_ : ContinuousOn e.tipLog (Iic T))
    (_ : e.η u + q = arc 0) (_ : e.η t + q = arc 1) (_ : (fun s => e.η s + q) '' Icc u t = arc '' Icc 0 1)
    (_ : e.η t₀ + q = arc τ₀) (j : ℤ)
    (_ : θ (arc τ₀) = (e.tipLog t₀).im + (lineLog (e.trace u) (e.η u) (e.η t₀)).im + 2 * π * j),
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Ioo (-r) r, ∀ (l : Filter ℂ) (g : ℂ → ℂ),
      (∀ᶠ z in l, g z ∈ ball (arc τ₀) ρ \ arc '' Icc 0 1) →
      (Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (P.θL + w))) →
        Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
          arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l
          (𝓝 ((Seed.flow k 0 0).C - 2 * lam k + (-j : ℤ) * period k))) ∧
      (Tendsto (fun z => J (baseArc arc) (g z - arc 0)) l (𝓝 (cis (P.θR + w))) →
        Tendsto (fun z => e.mean (Seed.flow k 0 0) T (g z - q) -
          arcField k (arc '' Icc 0 1) (arc 0) θ (g z)) l
          (𝓝 ((Seed.flow k 0 0).C + (-j : ℤ) * period k)))

/-- **The logarithm of `(η t - η s) / η t` runs continuously along the later line**, also through points where
the later line touches the earlier one. -/
def LineLogAlongStmt : Prop :=
  ∀ (e : PlaneRay) (T s r : ℝ), e.geometricTo T → s < r → r ≤ T → InjOn e.η (Icc s r) →
    (∀ t ≤ T, e.η t ≠ 0) →
    ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Ioc s r) ∧ (∀ t ∈ Ioc s r, Complex.exp (ψ t) = (e.η t - e.η s) / e.η t) ∧
      ∀ t ∈ Ioc s r, e.η t ∈ e.exterior s → ψ t = lineLog (e.trace s) (e.η s) (e.η t)

/-- **A bounded sequence of harmonic functions which vanish on the real segment keeps both in the limit.** -/
def HarmonicLimitOnSegmentStmt : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ∀ (D : ℕ → ℂ → ℝ) (D₀ : ℂ → ℝ) (M : ℝ),
    (∀ n, Harmonic (halfDisk ρ) (D n)) →
    (∀ n, ∀ x ∈ Ioo (-ρ) ρ, Tendsto (D n) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0)) →
    (∀ n, ∀ w ∈ halfDisk ρ, |D n w| ≤ M) →
    (∀ w ∈ halfDisk ρ, Tendsto (fun n => D n w) atTop (𝓝 (D₀ w))) →
    Harmonic (halfDisk ρ) D₀ ∧ ∀ x ∈ Ioo (-ρ) ρ, Tendsto D₀ (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0)

end IGBlueprint.PrintedP5
