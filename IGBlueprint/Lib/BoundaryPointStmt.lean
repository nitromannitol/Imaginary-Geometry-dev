import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import InteractingSLE.Spec.Sec2.MartingaleFinalFlow

/-!
# A fixed boundary point carrying a force point: the statements

`SLE_κ(ρ)` with two force points on the right, one at `0⁺` of weight `r1` and one at `y > 0` of weight
`ry`. The line hits `[x, y)` when `x` is swallowed while `y` is not. The probability of this is at most
`((y - x) / y) ^ a` with `a = (r1 + 2) (r1 + ry + 4 - κ / 2) / κ`, so the hits do not accumulate at `y`
from below.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.BoundaryPoint

/-- The exponent at a fixed boundary point. -/
def exponent (κ r1 ry : ℝ) : ℝ := (r1 + 2) * (r1 + ry + 4 - κ / 2) / κ

/-- The event that `x` is swallowed, within the lifetime, while `y` is still alive. -/
def HitsBefore {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (x y : ℝ) : Set Ω :=
  {ω | ∃ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω ∧ Alive (fun u : ℝ => W u.toNNReal ω) y s ∧
    ¬ Alive (fun u : ℝ => W u.toNNReal ω) x s}

/-- **The one-point estimate with a force point at the point itself.** -/
def TwoWeightHitStmt : Prop :=
  ∀ (κ r1 ry y : ℝ), 0 < κ → -2 < r1 → κ / 2 - 4 < r1 + ry → 0 < y →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (VL : Fin 0 → ℝ≥0 → Ω → ℝ)
      (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution κ ![] ![0, y] ![] ![r1, ry] P 𝓕 W VL VR B ζ →
      ∀ x : ℝ, 0 < x → x < y →
        P (HitsBefore W ζ x y) ≤ ENNReal.ofReal (((y - x) / y) ^ exponent κ r1 ry)

/-- The hits do not accumulate at `y` from below. -/
def NoAccumulationStmt : Prop :=
  ∀ (κ r1 ry y : ℝ), 0 < κ → -2 < r1 → κ / 2 - 4 < r1 + ry → 0 < y →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (VL : Fin 0 → ℝ≥0 → Ω → ℝ)
      (VR : Fin 2 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution κ ![] ![0, y] ![] ![r1, ry] P 𝓕 W VL VR B ζ →
      ∀ᵐ ω ∂P, ¬ ∀ x ∈ Ioo (0 : ℝ) y, ω ∈ HitsBefore W ζ x y

theorem exponent_pos {κ r1 ry : ℝ} (hκ : 0 < κ) (h1 : -2 < r1) (h2 : κ / 2 - 4 < r1 + ry) :
    0 < exponent κ r1 ry :=
  div_pos (mul_pos (by linarith) (by linarith)) hκ

/-- The second statement follows from the first. -/
theorem noAccumulation_of_hit (h : TwoWeightHitStmt) : NoAccumulationStmt := by
  intro κ r1 ry y hκ h1 h2 hy Ω _ P _ 𝓕 W VL VR B ζ hE
  have ha := exponent_pos hκ h1 h2
  have hle : ∀ x ∈ Ioo (0 : ℝ) y, P {ω | ∀ x ∈ Ioo (0 : ℝ) y, ω ∈ HitsBefore W ζ x y} ≤
      ENNReal.ofReal (((y - x) / y) ^ exponent κ r1 ry) := fun x hx =>
    (measure_mono fun ω hω =>
      (show ∀ x ∈ Ioo (0 : ℝ) y, ω ∈ HitsBefore W ζ x y from hω) x hx).trans
      (h κ r1 ry y hκ h1 h2 hy P 𝓕 W VL VR B ζ hE x hx.1 hx.2)
  have hlim : Filter.Tendsto (fun x : ℝ => ENNReal.ofReal (((y - x) / y) ^ exponent κ r1 ry))
      (nhdsWithin y (Iio y)) (nhds 0) := by
    have c : Continuous fun x : ℝ => ((y - x) / y) ^ exponent κ r1 ry :=
      (by fun_prop : Continuous fun x : ℝ => (y - x) / y).rpow_const fun _ => Or.inr ha.le
    have := (ENNReal.continuous_ofReal.comp c).tendsto y
    simp only [Function.comp_def, sub_self, zero_div, Real.zero_rpow ha.ne',
      ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : P {ω | ∀ x ∈ Ioo (0 : ℝ) y, ω ∈ HitsBefore W ζ x y} = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT hy] with x hx using hle x hx))
  simpa only [ae_iff, not_not] using h0

end IGBlueprint.Lib.BoundaryPoint
