import IGBlueprint.Lib.PrintedP8aEnds

/-!
# Where a line cannot meet the end point of another line: the cases which need no conditional law

Two boundary flow lines, `η` from `x` with angle `θ` and `η'` from `y > x` with angle `φ > θ`, each with the almost
sure properties `LineData`.  A line of finite lifetime ends at a real point where a threshold is reached.  If the
threshold of `η` is reached on its left side, then the other line is not alive there, since its height is larger; so
`η'` never visits the point.  The same holds for `η` and an end point of `η'` on its right side.  A jump point of the
boundary data which is not the start of the other line is not visited either.

The cases which remain are an end point of `η` on its right side and an end point of `η'` on its left side.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (chiC)
open InteractingSLE (sleLambda)
open InteractingSLE.PiecewiseConstantBoundaryData (leftLim rightLim)
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

namespace P8a

variable {η η' : ℝ≥0 → ℂ} {ζ ζ' : ℝ≥0∞} {x y θ φ κ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ}

theorem chiC_pos (hk : 0 < κ) (hk4 : κ < 4) : 0 < chiC κ := by
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 hk
  have h2 : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hk.le
  unfold chiC
  rw [sub_pos, div_lt_div_iff₀ two_pos hs]
  linarith

/-- The end point of a line of finite positive lifetime is its real part. -/
theorem end_eq_re (hd : LineData η ζ x θ κ b J) {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) = ζ) :
    η T = ((η T).re : ℂ) :=
  Complex.ext rfl (by simpa using (hd.term T hT0 hT).1)

/-- **A left threshold of `η` is never visited by `η'`.** -/
theorem miss_left_end (hk : 0 < κ) (hk4 : κ < 4) (hxy : x < y) (hθφ : θ < φ)
    (hd : LineData η ζ x θ κ b J) (hd' : LineData η' ζ' y φ κ b J)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) = ζ) (hz : (η T).re ≤ x)
    (hthr : sleLambda κ ≤ leftLim b (η T).re + θ * chiC κ)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ') : η' t ≠ η T := by
  intro he
  have h1 := (hd'.live t ht (η T).re (he.trans (end_eq_re hd hT0 hT))).1 (hz.trans hxy.le)
  have h2 := mul_lt_mul_of_pos_right hθφ (chiC_pos hk hk4)
  linarith

/-- **A right threshold of `η'` is never visited by `η`.** -/
theorem miss_right_end (hk : 0 < κ) (hk4 : κ < 4) (hxy : x < y) (hθφ : θ < φ)
    (hd : LineData η ζ x θ κ b J) (hd' : LineData η' ζ' y φ κ b J)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) = ζ') (hz : y ≤ (η' T).re)
    (hthr : rightLim b (η' T).re + φ * chiC κ ≤ -sleLambda κ)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < ζ) : η s ≠ η' T := by
  intro he
  have h1 := (hd.live s hs (η' T).re (he.trans (end_eq_re hd' hT0 hT))).2 (hxy.le.trans hz)
  have h2 := mul_lt_mul_of_pos_right hθφ (chiC_pos hk hk4)
  linarith

/-- A jump point of the data is not visited after time zero by a line which does not start there.  Here the end point
belongs to a line `η` and the visit to a line `η'` from `y`. -/
theorem miss_jump_end (hd : LineData η ζ x θ κ b J) (hd' : LineData η' ζ' y φ κ b J)
    {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) = ζ) (hJ : (η T).re ∈ J) (hne : (η T).re ≠ y)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < ζ') : η' t ≠ η T := fun he =>
  hd'.jump t ht0 ht (η T).re hJ hne (he.trans (end_eq_re hd hT0 hT))

end P8a

end IGBlueprint.PrintedIV
