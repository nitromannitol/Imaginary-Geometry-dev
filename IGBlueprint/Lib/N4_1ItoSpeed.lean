import IGBlueprint.Lib.N4_1ItoStop
import IGBlueprint.Lib.N4_1ItoSquareCell

/-! The pathwise square compensation uses only the spatial derivative
up to the stop. No smoothness at the stopping instant is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart

theorem square_clock_stopped {D I : ℝ≥0 → ℝ} {K : ℝ} {r : ℝ≥0}
    (hr : (r : ℝ) ≤ K) (hd : Continuous D)
    (hK : ∀ t, |D t| ≤ K) (hf : ∀ t, I (min t r) = I t)
    (he : ∀ t ≤ r, I t = ∫ u in (0 : ℝ)..t, D u.toNNReal ^ 2) :
    SquareClock D (fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, cut r (fun _ => 1) u)
      I K (cut r (fun _ => 1)) := by
  let α := cut r (fun _ => 1)
  let v := fun u : ℝ => D u.toNNReal ^ 2
  have ha : Measurable α := measurable_cut measurable_const
  have haK : ∀ u, |α u| ≤ 1 := abs_cut_le zero_le_one (fun _ => by simp)
  have hai := intervalIntegrable_of_bdd ha haK
  have hv : Measurable v := ((hd.comp continuous_real_toNNReal).pow 2).measurable
  have hvK (u : ℝ) : |v u| ≤ K ^ 2 := by
    unfold v
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK _) _
  have hdα := intervalIntegrable_of_bdd (hv.mul ha) (K := K ^ 2 * 1)
    (fun u => by rw [Pi.mul_apply,abs_mul];exact mul_le_mul (hvK u) (haK u) (abs_nonneg _) (sq_nonneg _))
  have hi (t : ℝ≥0) : I t = ∫ u in (0 : ℝ)..t, v u * α u := by
    have e : (fun u => v u * α u) = cut r v := by
      funext u
      simp only [α, cut]
      split <;> simp
    rw [e, integral_cut hv (sq_nonneg _) hvK (show (0 : ℝ) ≤ t from t.2) (show (0 : ℝ) ≤ r from r.2), ← hf t, he _ (min_le_right _ _),
      NNReal.coe_min]
  refine ⟨fun u v => hai u v, fun u => by unfold cut;split <;> norm_num,
    fun u v => hdα u v, fun u v => intervalIntegral.integral_interval_sub_left
      (hai 0 v) (hai 0 u), ?_, ?_⟩
  · intro s t
    rw [hi t, hi s]
    exact intervalIntegral.integral_interval_sub_left (hdα 0 t) (hdα 0 s)
  · intro s t _
    rw [integral_stopped_unit, integral_stopped_unit]
    exact (sub_le_self _ (NNReal.coe_nonneg _)).trans
      ((NNReal.coe_le_coe.mpr (min_le_right t r)).trans hr)

end IGBlueprint.Lib.N4_1
