import IGBlueprint.Lib.N79_1FedRepCrn
import IGBlueprint.Lib.N79_1FedRchKer

/-!
# `ReachStep` of node 79.1: the two parts

`Corn Ψ α r x₀ e`: a chart of the corner between the real line and the last arc of a ray, at the landing point `x₀`. The chart is defined in the
half disc of radius `r > 2`, the side `e` goes to the real line, with argument 0, and the origin goes to `x₀`.

* `FieldStep`: given the whole ray, the field read in a chart of the corner has the null sets of the field with constant data on the two sides. It comes
  from `N27_6Fin.finalField`, which holds for every gap.
* `CornStep`: for such a field lines from near rational points on the side `e` reach the other side of the corner, near the corner. It has no ray.

The data on the side of the arc are `λ - 2πχ` for `e = left` and `2πχ - λ` for `e = right`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Lands)
open IGBlueprint.Lib.N62_6Fin.Qk (fla)

/-- A chart of a corner on the real line. -/
structure Corn (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (r x₀ : ℝ) (e : Side) : Prop where
  two : 2 < r
  cont : ContinuousOn Ψ (closure (halfDisk r))
  inj : InjOn Ψ (closure (halfDisk r))
  diff : DifferentiableOn ℂ Ψ (halfDisk r)
  up : MapsTo Ψ (halfDisk r) H
  zero : Ψ 0 = x₀
  lift : Lift (halfDisk r) Ψ α
  wall : ∀ y ∈ e.ray, |y| < r → (Ψ y).im = 0
  flat : ∀ y ∈ e.ray, |y| < r → Tendsto α (𝓝[H] (y : ℂ)) (𝓝 0)
  flank : ∀ y ∈ e.opp.ray, |y| < r → 0 < (Ψ y).im

/-- The data at the corner: `w` on the side `e`, the height of the ray on the other side. -/
def corner (k : ℝ) (e : Side) (w : ℝ) : Steps := fla e w (period k - lam k)

/-- The field `h`, read in the chart of the corner, has the null sets of the field with constant data on the two sides. -/
def CornLaw (k : ℝ) (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (e : Side) (w : ℝ) (μ : Measure HField) : Prop :=
  μ.map (coordField (hCap 2) Ψ α (chi k)) ≪ (corner k e w).law.map (restrictField (hCap 2))

/-- **Part: the field in the corner, given the ray.** -/
def FieldStep : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ z ∈ H, ∃ κ : Ray → Measure HField,
  Given b.law (halfRay k 0 b z) id κ ∧ ∀ᵐ G ∂b.law, ∀ (v : Passage) (u t x₀ w : ℝ) (e : Side), Lands k b G z v u t x₀ w e →
    ∃ (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (r : ℝ), Corn Ψ α r x₀ e ∧ CornLaw k Ψ α e w (κ (halfRay k 0 b z G)) ∧
      Ψ '' (Complex.ofReal '' {y ∈ e.opp.ray | |y| < r}) ⊆ v.pos '' Ioo u t

/-- The curve `c` reaches the arc of the corner, and is near the corner and off its tip until then. -/
def Gets (Ψ : ℂ → ℂ) (e : Side) (ε : ℝ) (c : Curve) : Prop :=
  ∃ s ∈ unitInterval, (∃ a ∈ e.opp.ray, |a| < ε ∧ c.run s = pt (Ψ a)) ∧
    ∀ σ ∈ Icc 0 s, ∃ ζ ∈ closure (halfDisk ε), ζ ≠ 0 ∧ c.run σ = pt (Ψ ζ)

/-- **Part: lines from near points reach the arc.** `T` is a set of regular fields. -/
def CornStep : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∃ T : Set HField, (∀ᵐ G ∂b.law, G ∈ T) ∧
  ∀ (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (r x₀ w : ℝ) (e : Side), Corn Ψ α r x₀ e → (∀ᶠ y in 𝓝 x₀, y ∉ b.changes → b.value y = w) → |w| < lam k →
    ∀ μ : Measure HField, IsProbabilityMeasure μ → (∀ᵐ h ∂μ, h ∈ T) → CornLaw k Ψ α e w μ →
      ∀ᵐ h ∂μ, ∀ ε : ℝ, 0 < ε → ∃ y : ℚ, (y : ℝ) - x₀ ∈ e.ray ∧ |(y : ℝ) - x₀| < ε ∧ (b.word k y 0).ready ∧ Gets Ψ e ε (b.line k y 0 h)

end IGBlueprint.Lib.N79_1FedRch
