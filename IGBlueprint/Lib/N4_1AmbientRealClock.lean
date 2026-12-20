import IGBlueprint.Lib.N4_1AmbientClockStops
import IGBlueprint.Lib.N4_1AmbientClockPairing

/-! Extend the positive capacity clock and inverse to real times for
interval substitution, retaining their exact positive-time values. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def ambientRealClock (s : ℝ≥0 → ℝ≥0) (x : ℝ) : ℝ :=
  if x < 0 then x else (s x.toNNReal : ℝ)

theorem ambientRealClock_nonneg (s : ℝ≥0 → ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    ambientRealClock s x = (s x.toNNReal : ℝ) := if_neg (not_lt_of_ge hx)

theorem ambientRealClock_coe (s : ℝ≥0 → ℝ≥0) (x : ℝ≥0) :
    ambientRealClock s x = s x := by
  rw [ambientRealClock_nonneg s x.coe_nonneg,Real.toNNReal_coe]

theorem ambientRealClock_strictMono {s : ℝ≥0 → ℝ≥0} (hs : StrictMono s) :
    StrictMono (ambientRealClock s) := by
  intro x y hxy
  by_cases hy : y < 0
  · simp [ambientRealClock,hy,hxy.trans hy,hxy]
  · rw [ambientRealClock_nonneg _ (le_of_not_gt hy)]
    by_cases hx : x < 0
    · simpa [ambientRealClock,hx] using hx.trans_le (s y.toNNReal).coe_nonneg
    · rw [ambientRealClock_nonneg _ (le_of_not_gt hx)]
      exact NNReal.coe_lt_coe.2 (hs ((Real.toNNReal_lt_toNNReal_iff_of_nonneg (le_of_not_gt hx)).2 hxy))

theorem ambientRealClock_inverse {s r : ℝ≥0 → ℝ≥0} (hinv : Function.LeftInverse r s) :
    Function.LeftInverse (ambientRealClock r) (ambientRealClock s) := by
  intro x
  by_cases hx : x < 0
  · simp [ambientRealClock,hx]
  · rw [ambientRealClock_nonneg _ (le_of_not_gt hx),ambientRealClock_coe,hinv,Real.coe_toNNReal _ (le_of_not_gt hx)]

theorem ambientRealClock_continuousOn {s : ℝ≥0 → ℝ≥0} (hs : Continuous s) (T : ℝ≥0) :
    ContinuousOn (ambientRealClock s) (Icc 0 (T:ℝ)) :=
  (NNReal.continuous_coe.comp (hs.comp continuous_real_toNNReal)).continuousOn.congr
    (fun x hx => ambientRealClock_nonneg s hx.1)

end IGBlueprint.Lib.N4_1
