import IGBlueprint.Lib.N4_1DriverCorrection
import IGBlueprint.Couplings

/-! The two actual Poisson coefficients have a bounded difference on the
buffered observation after transporting the second innovation to old time. -/
set_option autoImplicit false
noncomputable section
open Set Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- The singular Poisson terms cancel on active points, and both vanish on
lost points. This is a pointwise bound for the actual chordal couplings. -/
theorem ambient_poisson_difference {X Y : Drive} {t s : ℝ≥0} {z z' w v : ℂ}
    {f : ℂ → ℂ} {a K : ℝ} (hK : 0 ≤ K)
    (hactive : ((t : ℝ≥0∞) < X.life ∧ z ∈ H \ X.hull t) ↔
      ((s : ℝ≥0∞) < Y.life ∧ z' ∈ H \ Y.hull s))
    (hcenter : (t : ℝ≥0∞) < X.life ∧ z ∈ H \ X.hull t →
      X.centered t z = v-w ∧ Y.centered s z' = f v-f w ∧ w ≠ v ∧ f w ≠ f v ∧
        deriv f w = a ∧ ‖driverCorrection f w v‖ ≤ K) :
    |chordPoisson X t z - a * chordPoisson Y s z'| ≤ 2*K := by
  by_cases h : (t : ℝ≥0∞) < X.life ∧ z ∈ H \ X.hull t
  · obtain ⟨hX,hY,hw,hf,ha,hb⟩ := hcenter h
    unfold chordPoisson
    rw [if_pos h,if_pos (hactive.mp h),hX,hY,← one_div,← one_div,shared_noise hw hf a ha,abs_mul]
    rw [abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0),neg_neg]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hb) (by norm_num)
  · unfold chordPoisson
    rw [if_neg h,if_neg (fun hy => h (hactive.mpr hy))]
    simp [hK]

end IGBlueprint.Lib.N4_1
