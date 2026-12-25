import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.PrintedP5Stops
import IGBlueprint.Lib.PrintedP5SizeCut

/-!
# IG IV, Theorem 1.7, last part: the rule which stops a line, definitions

Boxes, weights and the rule `truncSize`, and the truncated variations of a line as functions of its
time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- Boxes for a line from `u` in logarithmic coordinates: compact sets over `U`, each in the
interior of the next, which fill all of the part over `U`; the start is inside the first. The
exponential never vanishes, so the image of a box is compact in `U` without `0`. -/
structure OffBoxes (U : Window) (u : ℂ) (K : ℕ → Set ℂ) : Prop where
  compact : ∀ n, IsCompact (K n)
  subset : ∀ n, K n ⊆ Complex.exp ⁻¹' points U
  step : ∀ n, K n ⊆ interior (K (n + 1))
  fill : Complex.exp ⁻¹' points U ⊆ ⋃ n, K n
  start : u ∈ interior (K 0)

/-- The weighted sum of the truncated variations of a curve, with the meshes of `Curve.clock`. -/
def variationSum (e : ℕ → ℝ) (c : Curve) : ℝ :=
  ∑' k : ℕ, e k * Curve.truncatedVariation c.rep 1 ((1 / 2 : ℝ) ^ (k + 1))

/-- The first time at which the weighted sum of the line reaches `n + 1` or the line is not in the
interior of the box `n`. -/
def truncTime (e : ℕ → ℝ) (K : ℕ → Set ℂ) (n : ℕ) (a : OffRay) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ((n : ℝ) + 1 ≤ variationSum e (a.liftedPart t) ∨ a.u t ∉ interior (K n))}

/-- **The rule**: the size of the line at that time. -/
def truncSize (e : ℕ → ℝ) (K : ℕ → Set ℂ) (n : ℕ) (a : OffRay) : ℝ := a.size (truncTime e K n a)

/-- Weights for the line `a`: they are positive, and almost surely the weighted sum of the truncated
variations converges at every time. -/
structure OffWeights {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → OffRay) (e : ℕ → ℝ) :
    Prop where
  pos : ∀ k, 0 < e k
  fin : ∀ᵐ x ∂P, ∀ t : ℝ, 0 ≤ t → Summable fun k : ℕ =>
    e k * Curve.truncatedVariation ((a x).liftedPart t).rep 1 ((1 / 2 : ℝ) ^ (k + 1))

/-- The truncated variation of the line up to the time `t`, with the mesh `2 ^ (-k-1)`. -/
def lineVar (a : OffRay) (k : ℕ) (t : ℝ) : ℝ :=
  Curve.truncatedVariation (a.liftedPart t).rep 1 ((1 / 2 : ℝ) ^ (k + 1))

/-- The weighted sum of the truncated variations of the line up to the time `t`. -/
def linePhi (e : ℕ → ℝ) (a : OffRay) (t : ℝ) : ℝ := variationSum e (a.liftedPart t)

theorem linePhi_eq (e : ℕ → ℝ) (a : OffRay) (t : ℝ) : linePhi e a t = ∑' k, e k * lineVar a k t :=
  rfl

end IGBlueprint.PrintedP5
