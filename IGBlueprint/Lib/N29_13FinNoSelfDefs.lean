import IGBlueprint.Lib.N29_13FinDefs

/-!
# Node 29.13: the path does not run along itself, the statements

`z` is a flow path from an interior point, on the whole line and in the logarithmic plane (`Run`); `ex z` is the path itself.
A common directed arc `Co x y s t` starts at the times `s` of `x` and `t` of `y`.

* `NoSelfArc`: no later piece of the path is an earlier piece again, in either direction, whatever the numbers of turns
  round the origin of the two pieces are.
* `NoCoStep`: the case of a simple loop in the logarithmic plane.
* `NoLapStep`: the path does not repeat itself for ever with the same number `i ≠ 0` of additional turns.

All three hold for every seed with parameter below 4 and for every angle; no bound of the angle is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

variable (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)

/-- **The path does not run along itself**, forward (first part) or backward (second part). -/
def NoSelfArc : Prop :=
  ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
    ∀ s t, s < t → ¬ Co (ex z) (ex z) s t ∧ ¬ Co (ex z) (neg (ex z)) s (-t)

/-- **A simple loop is not run again.** -/
def NoCoStep : Prop :=
  ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
    ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ Co (ex z) (ex z) a b

/-- **The path does not repeat itself with additional turns.** -/
def NoLapStep : Prop :=
  ∀ᵐ H ∂plaw p, ∀ (j : ℤ) (u₀ : ℂ) (z : ℝ → ℂ), Run hk hG F (φ + j * p.r / p.σ) w H u₀ z →
    ∀ (i : ℤ) (s : ℝ) (R : ℝ → ℝ), i ≠ 0 → ContinuousOn R (Ici s) → StrictMonoOn R (Ici s) →
      (∀ t ∈ Ici s, t < R t) → ¬ ∀ t ∈ Ici s, z (R t) = deck i (z t)

end IGBlueprint.Lib.N29_13Fin
