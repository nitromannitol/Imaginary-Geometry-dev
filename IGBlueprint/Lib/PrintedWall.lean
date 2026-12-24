import IGBlueprint.WallArrival
import IGBlueprint.RayFamilies
import IGBlueprint.Boundary

/-!
# IG IV, Theorem 1.7, last sentence: a segment of the boundary in place of the second line

The domain is the upper half-plane and the boundary data are piecewise constant. The line which
stops is the *arriving* line `η₁`; the boundary has taken the place of `η₂`, so there is nothing
else which could stop. (The print says `η₂`.)

`Δ` is the signed height difference: positive for a bounce, zero for a merge, negative for a
crossing. A landing has two sides. For a side `e` the wall used is the part of the real line at
the inputs `e.opp`, as in node 27.6: `e = right` is the wall to the left of the landing point,
`e = left` the wall to its right. A line from an interior point has both sides; a line from the
real line goes on, if at all, on the side of infinity.

Statements only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV
open scoped Classical

/-- **Interior start, the range.** A ray which ends at a point `y` of the real line inside a
segment of constant data has, on each side, a height difference to the segment, and it lies in
`(-πχ, 2λ - πχ)`. -/
theorem wall_range_interior {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, y ∉ b.changes → Ray.lands hWin z (γ ω) (realPt y) →
      let A := Passage.ray hWin z (γ ω) k θ
      ∀ e : Side, (∃ d, A.wallGap k y (b.value y) e d) ∧
        ∀ d, A.wallGap k y (b.value y) e d →
          e.sign * d ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) := by
  sorry

/-- The half-disk of radius `r` at the point `y` of the real line, in the coordinate centred at
`z`. The value on the wall is the one of the field with the angle `θ` added. -/
def flatCollar (k θ : ℝ) (b : Steps) (z : ℂ) (y r : ℝ) : WallCollar where
  r := r
  f w := w + (y - z)
  arg _ := 0
  turn _ _ := 0
  branch w := (w + (y - z)).arg
  value := b.value y + θ * chi k

/-- **Interior start, stop or bounce.** Given the whole ray, at a landing inside the segment and
on each side `e`: for `Δ ≤ 0` the word of the field seen from the landing point is at the
threshold, so the line cannot go on along that side. This part is arithmetic. For `0 < Δ` the word
is legal and the line of the conditional field from the landing point along that side exists and is
determined by the field. The two `Δ` add up to `2λ - 2πχ`, so the other side can be positive when
one is not. The ray itself ends, by its definition, at its first landing. The statement is
`landingRule` of 27.6 for the half-disk at `y`. -/
theorem wall_rule_interior {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (y r : ℝ) (hr : 0 < r) (hrz : r ≤ z.im) (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) :
    let V := around hWin z
    (flatCollar k θ b z y r).good (.flow k 0 0) V (fun w => b.mean (w + z) + θ * chi k) ∧
    Conditional P γ (fun ω => moveField V z (θ * chi k) (h ω))
      ((flatCollar k θ b z y r).landingRule (.flow k 0 0)) := by
  sorry

/-- **Start on the real line.** A line from `x` which is at a point `y ≠ x` of the real line, inside
a segment of constant data, at a time `t` up to the end `ζ` of its life: the height difference on
the side of infinity lies in `(-πχ, 2λ - πχ)`, and the line stops there exactly if it is not
positive. For `x < y` it is `λ + b(y) + θχ`, for `y < x` it is `λ - b(y) - θχ`. -/
theorem wall_rule_boundary {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (y : ℝ), 0 < t → (t : ℝ≥0∞) ≤ ζ ω → y ∉ b.changes → η ω t = y →
      ∀ e : Side, 0 < e.sign * (x - y) →
        let Δ := lam k - e.sign * (b.value y + θ * chi k)
        Δ ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) ∧ (Δ ≤ 0 ↔ (t : ℝ≥0∞) = ζ ω) := by
  sorry

end IGBlueprint.PrintedIV
