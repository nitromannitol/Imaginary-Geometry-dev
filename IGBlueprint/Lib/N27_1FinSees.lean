import IGBlueprint.Lib.N28_2FinAtlas
import IGBlueprint.Arrivals

/-!
# Node 27.1: the two statements which the last pieces share

`FixedDisc k`: the second clause of node 27.1 at a constant time, for the standard family of rays over the
zero boundary field of a disc. `Sees`: as long as a model ray `g'` from `i` in the half-plane stays in `A`,
the ray `g` from `z` in `U` is its image under the conformal map `f`, with the lift of the angle.
This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Std raysOf)

/-- The statement `N27_1Q1.FixedTrials` for the standard families over the zero boundary field of a disc. -/
def FixedDisc (k : ℝ) :=
  ∀ (R : ℝ), 0 < R → ∀ (P : Measure (Std (ballWin 0 R))) (z : ℕ → ℂ) (θ : ℝ),
    OrdinaryFamily (.proper (ballWin 0 R) 0) k P z (fun _ => θ) Prod.fst raysOf →
    ∀ (q : ℝ) (s : Std (ballWin 0 R) → ℝ) (i : Std (ballWin 0 R) → ℕ → ℕ) (e : Side),
      let V := around (ballWin 0 R) (z 0)
      let a := fun x j => Passage.ray (ballWin 0 R) (z j) (raysOf x j) k θ
      Recovers P (fun x => Ray.history V (raysOf x 0) q) (fun x => (s x, i x)) →
      ∀ᵐ x ∂P, Ray.live V (raysOf x 0) q → s x < q → (a x 0).isolatedIn ((a x 0).I ∩ Iic q) (s x) →
        (a x 0).pos (s x) ≠ z 0 → Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
        (a x 0).approaching (s x) e (z ∘ i x) →
        ∀ O ∈ 𝓝 ((a x 0).pos (s x)), ∃ᶠ n in atTop, (a x 0).trial (a x (i x n)) k e q O

/-- The ray `g` from `z` in `U` is the image under `f` of the ray `g'` from `i` in the half-plane, as long as
`g'` stays in `A`. The function `ω` is the change of time. The logarithms of the two rays, seen from the
seeds, differ by the logarithm `G` of `(f w - z)/(w - i)`, whose imaginary part at `i` is the given argument
`α` of `f'`. -/
def Sees (k : ℝ) (U : Window) (z : ℂ) (θ : ℝ) (A : Window) (f : ℂ → ℂ) (α : ℂ → ℝ) (g' g : Ray) : Prop :=
  let a := Passage.ray hWin Complex.I g' k 0
  let b := Passage.ray U z g k θ
  let J := {t | t ∈ a.I ∧ ∀ s ≤ t, a.pos s ∈ points A}
  ∃ ω : ℝ → ℝ, StrictMonoOn ω J ∧ ContinuousOn ω J ∧ Tendsto ω atBot atBot ∧ (∀ t ∈ J, ω t ∈ b.I) ∧
    (∀ t ∈ J, b.pos (ω t) = f (a.pos t)) ∧
    ∃ G : ℂ → ℂ, ContinuousOn G (points A) ∧ (∀ w ∈ points A, (w - Complex.I) * Complex.exp (G w) = f w - z) ∧
      (G Complex.I).im = α Complex.I ∧
      ∀ t ∈ J, Ray.logPath (around U z) g (ω t) = Ray.logPath (around hWin Complex.I) g' t + G (a.pos t)

end IGBlueprint.Lib.N27_1Fin
