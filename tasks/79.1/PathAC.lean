import IGBlueprint.Radial

/-! 79.1, the path part (i) of the comparison for `fore_followed`: the driver law of one word is absolutely
continuous to the driver law of another word from the same start, on the paths where the gaps of both words stay away
from the marks. STATED ONLY (`sorry`); the two examples below are the test. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real

namespace IGBlueprint.ForePath

open IGBlueprint

/-- The force points of the word `b`, moved by the driver path `W`, stay `δ` away from the driver up to time `T`.
This is a property of `W` alone (the solutions are unique while the gaps stay away from `0` and `2π`). -/
def Apart (b : CircleWord) (W : Angle) (δ : ℝ) (T : ℝ≥0) : Prop :=
  ∃ V : b.Idx → ℝ≥0 → ℝ, ∀ i, Continuous (V i) ∧ ∀ t : ℝ≥0, t ≤ T →
    V i t = b.v i + (∫ u in (0 : ℝ)..t, Real.cot ((V i u.toNNReal + b.offset i - W u.toNNReal) / 2)) ∧
    δ ≤ V i t + b.offset i - W t ∧ V i t + b.offset i - W t ≤ 2 * π - δ

/-- the driver up to time `T` -/
def cut (T : ℝ≥0) (r : Radial) : Angle := fun t => r.W (min t T)

/-- **(i)** (Girsanov with a drift difference bounded up to the exit time, and uniqueness of the SDE up to it). -/
theorem path_ac (q : ℝ) (hq : 0 < q) (a b : CircleWord) (ha : a.ordered) (hb : b.ordered) (hw : a.w = b.w)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ≥0) :
    ((radial q 0 a).restrict {r | Apart a r.W δ T ∧ Apart b r.W δ T}).map (cut T) ≪
      (radial q 0 b).map (cut T) := by
  sorry

/-- Test 1: the property can hold, for a word with any marks at the antipode of the driver. -/
example (b : CircleWord) (hb : ∀ i, b.v i + b.offset i - b.w = π) (δ : ℝ) (hδ : δ ≤ π) (T : ℝ≥0) :
    Apart b (fun _ => b.w) δ T := by
  refine ⟨fun i _ => b.v i, fun i => ⟨continuous_const, fun t _ => ?_⟩⟩
  have h : b.v i + b.offset i - b.w = π := hb i
  simp only [h, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, intervalIntegral.integral_zero,
    add_zero, true_and]
  exact ⟨hδ, by linarith⟩

/-- Test 2: the use of (i). What holds for almost every driver of `b` holds for the drivers of `a` on the good
paths. -/
example (q : ℝ) (hq : 0 < q) (a b : CircleWord) (ha : a.ordered) (hb : b.ordered) (hw : a.w = b.w)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ≥0) (P : Angle → Prop) (hP : ∀ᵐ W ∂(radial q 0 b).map (cut T), P W) :
    ∀ᵐ W ∂((radial q 0 a).restrict {r | Apart a r.W δ T ∧ Apart b r.W δ T}).map (cut T), P W :=
  (path_ac q hq a b ha hb hw δ hδ T).ae_le hP

end IGBlueprint.ForePath
