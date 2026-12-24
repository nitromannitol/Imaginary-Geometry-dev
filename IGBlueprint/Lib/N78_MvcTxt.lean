import IGBlueprint.Lib.N78_MvaDef
import IGBlueprint.Lib.N78_KmvWrd

/-!
# Node 78.1, `ContSidesStep`: the one open part

`PathWideStep`: the values of the explicit mean `flowMean` (`N78_KmvWrd`) at the sides of the boundary line, in all charts, in two respects stronger than
`PathSidesStep` without a stop.
* WIDE: a run of the line may touch the real line (`WideFwd`, `WideBwd` instead of `RunsFwd`, `RunsBwd`), and it still has ONE integer. In the slit of a seed line the
  real points of the far bank are inner points of the half plane; for `8/3 < q` the continuation touches them in a Cantor set of times, and `PathSides`, which
  ties only two neighbouring intervals, does not carry the integer over such a set.
* UNIFORM: one Borel set of pairs (word, line), of full measure for EACH word, on which the values hold. The word of the slit changes with the seed line, and
  statements `for each word almost surely` cannot be put together over uncountably many words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

/-- `φ` sends `(s, t)` along the line `c` at the times `τ`; the points may be real. -/
def OnWide (φ : ℂ → ℂ) (c : Curve) (τ : ℝ → ℝ) (s t : ℝ) : Prop :=
  ContinuousOn τ (Ioo s t) ∧ ∀ x ∈ Ioo s t, τ x ∈ Icc (0 : ℝ) 1 ∧ pt (φ x) = c.run (τ x)

def WideFwd (φ : ℂ → ℂ) (c : Curve) (s t : ℝ) : Prop := ∃ τ, OnWide φ c τ s t ∧ StrictMonoOn τ (Ioo s t)
def WideBwd (φ : ℂ → ℂ) (c : Curve) (s t : ℝ) : Prop := ∃ τ, OnWide φ c τ s t ∧ StrictAntiOn τ (Ioo s t)

/-- The values at the sides of a line of angle 0 from the origin; its runs may touch the walls. -/
structure WideSides (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c : Curve) : Prop where
  side : ∀ φ a, IsChart T φ a → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ bar s t) →
    (WideFwd φ c s t → ∃ k : ℤ, HasVal q g φ a s t (-lam q - 2 * π * chi q * (k : ℝ))) ∧
    (WideBwd φ c s t → ∃ k : ℤ, HasVal q g φ a s t (lam q - 2 * π * chi q * (k : ℝ)))
  start : ∀ φ a, IsChart T φ a → ∀ s x0 t : ℝ, s < x0 → x0 < t → ContinuousOn φ (H ∪ bar s t) → pt (φ x0) = c.run 0 → ∀ m : ℤ,
    (OnWall φ a s x0 m → WideFwd φ c x0 t → HasVal q g φ a x0 t (-lam q - 2 * π * chi q * (m : ℝ))) ∧
    (WideBwd φ c s x0 → OnWall φ a x0 t m → HasVal q g φ a s x0 (lam q - 2 * π * chi q * (m : ℝ)))
  land : ∀ y : ℝ, y ≠ 0 → ∀ φ a, IsChart T φ a → ∀ s x0 t : ℝ, s < x0 → x0 < t → ContinuousOn φ (H ∪ bar s t) → φ x0 = (y : ℂ) → ∀ m : ℤ,
    (OnWall φ a s x0 m → WideBwd φ c x0 t → HasVal q g φ a x0 t (lam q - 2 * π * chi q * ((m : ℝ) + if 0 < y then 1 else 0))) ∧
    (WideFwd φ c s x0 → OnWall φ a x0 t m → HasVal q g φ a s x0 (-lam q - 2 * π * chi q * ((m : ℝ) - if 0 < y then 0 else 1)))

/-- What the explicit mean `flowMean q v c` does at the line `c` of the word `v`. -/
structure WideGood (q : ℝ) (v : Word) (c : Curve) : Prop where
  harm : Harmonic (H \ c.finiteTrace) (flowMean q v c)
  int : LocallyIntegrableOn (flowMean q v c) (points hWin)
  wall : WallValues q v c.finiteTrace (flowMean q v c)
  sides : WideSides q c.finiteTrace (flowMean q v c) c

/-- **Open.** The boundary line alone, without a stop. -/
def PathWideStep : Prop :=
  ∀ q : ℝ, flowing q → ∃ A : Set (Word × Curve), MeasurableSet A ∧ (∀ v : Word, v.ready → ∀ᵐ h ∂v.field q, (v, graphPath q v h) ∈ A) ∧
    ∀ v c, v.ready → (v, c) ∈ A → WideGood q v c

end IGBlueprint.Lib.N78_Mvc
