import MoT.S03F3Def
import MoT.S03F1I

/-!
# F3, part K: the sections as pins

The circle and the semicircle of radius `e^x`, by scaling from radius one, and their potentials.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1
open QuantumZipper (foldH measurable_foldH)

instance (x : ℝ) : IsProbabilityMeasure (circAt x) := by unfold circAt; infer_instance
instance (x : ℝ) : IsProbabilityMeasure (semiAt x) := by unfold semiAt; infer_instance

theorem measurable_mulr (r : ℝ) : Measurable fun w : ℂ => (r : ℂ) * w := measurable_const_mul _

theorem circ_scale (r : ℝ) : QuantumZipper.circleUnif 0 r = circ.map fun w => (r : ℂ) * w := by
  unfold circ QuantumZipper.circleUnif
  rw [Measure.map_smul _ (measurable_mulr r).aemeasurable, Measure.map_map (measurable_mulr r) (continuous_circleMap 0 1).measurable]
  congr 2
  funext θ; simp [circleMap]

theorem fold_scale {r : ℝ} (hr : 0 < r) (w : ℂ) : foldH ((r : ℂ) * w) = (r : ℂ) * foldH w := by
  unfold QuantumZipper.foldH
  have e : ((r : ℂ) * w).im = r * w.im := by simp
  by_cases h : 0 ≤ w.im
  · rw [ite_eq_left h, ite_eq_left (by rw [e]; positivity)]
  · rw [ite_eq_right h, ite_eq_right (by rw [e]; exact not_le.2 (mul_neg_of_pos_of_neg hr (not_le.1 h)))]
    simp

theorem semi_scale {r : ℝ} (hr : 0 < r) : QuantumZipper.foldedCircle 0 r = semi.map fun w => (r : ℂ) * w := by
  unfold semi QuantumZipper.foldedCircle
  rw [show QuantumZipper.circleUnif 0 1 = circ from rfl, circ_scale,
    Measure.map_map measurable_foldH (measurable_mulr r), Measure.map_map (measurable_mulr r) measurable_foldH]
  congr 1
  funext w; exact fold_scale hr w

theorem ae_ne_semi (z : ℂ) : ∀ᵐ w ∂semi, z - w ≠ 0 := by
  have m : MeasurableSet {w : ℂ | z - w ≠ 0} :=
    (measurableSet_eq_fun (measurable_const.sub measurable_id) measurable_const).compl
  refine (ae_map_iff measurable_foldH.aemeasurable m).2 ?_
  filter_upwards [ae_ne z, ae_ne (star z)] with w h1 h2
  rcases foldH_cases w with h | h <;> rw [h]
  · exact h1
  · intro h3
    apply h2
    have := congrArg star h3
    simpa using this

theorem kerC_scale {r : ℝ} (hr : 0 < r) {z w : ℂ} (h : (r : ℂ)⁻¹ * z - w ≠ 0) :
    kerC z ((r : ℂ) * w) = kerC ((r : ℂ)⁻¹ * z) w - Real.log r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : z - (r : ℂ) * w = (r : ℂ) * ((r : ℂ)⁻¹ * z - w) := by field_simp
  unfold kerC
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.2 h)]
  ring

theorem scale_int {σ : Measure ℂ} [IsProbabilityMeasure σ] (hn : ∀ z, ∀ᵐ w ∂σ, z - w ≠ 0)
    (hi : ∀ z, Integrable (kerC z) σ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Integrable (kerC z) (σ.map fun w => (r : ℂ) * w) ∧
      pot kerC (σ.map fun w => (r : ℂ) * w) z = pot kerC σ ((r : ℂ)⁻¹ * z) - Real.log r := by
  have h1 : (fun w => kerC z ((r : ℂ) * w)) =ᵐ[σ] fun w => kerC ((r : ℂ)⁻¹ * z) w - Real.log r :=
    (hn _).mono fun w hw => kerC_scale hr hw
  refine ⟨(integrable_map_measure (meas_kerC z).aestronglyMeasurable (measurable_mulr r).aemeasurable).2
    (((hi _).sub (integrable_const _)).congr h1.symm), ?_⟩
  unfold pot
  rw [integral_map (measurable_mulr r).aemeasurable (meas_kerC z).aestronglyMeasurable, integral_congr_ae h1,
    integral_sub (hi _) (integrable_const _)]
  simp

theorem scale_pin {U : Window} {σ : Measure ℂ} (hσ : IsPin U σ) (hn : ∀ z, ∀ᵐ w ∂σ, z - w ≠ 0) {r : ℝ}
    (hr : 0 < r) (hU : MapsTo (fun w => (r : ℂ) * w) (points U) (points U)) :
    IsPin U (σ.map fun w => (r : ℂ) * w) := by
  have := hσ.prob
  refine ⟨inferInstance, ?_, ?_, fun z => (scale_int hn hσ.int hr z).1, ?_⟩
  · obtain ⟨R, hR⟩ := hσ.bdd
    refine ⟨r * R, (ae_map_iff (measurable_mulr r).aemeasurable (measurableSet_le measurable_norm measurable_const)).2 ?_⟩
    filter_upwards [hR] with w hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; gcongr
  · refine (ae_map_iff (measurable_mulr r).aemeasurable isClosed_closure.measurableSet).2 ?_
    filter_upwards [hσ.mem] with w hw
    exact map_mem_closure (continuous_const.mul continuous_id) hw hU
  · rw [show pot kerC (σ.map fun w => (r : ℂ) * w) = fun z => pot kerC σ ((r : ℂ)⁻¹ * z) - Real.log r from
      funext fun z => (scale_int hn hσ.int hr z).2]
    exact (hσ.cont.comp (continuous_const.mul continuous_id)).sub continuous_const

theorem circAt_isPin (x : ℝ) : IsPin ⊤ (circAt x) := by
  unfold circAt; rw [circ_scale]
  exact scale_pin circ_isPin ae_ne (Real.exp_pos x) fun _ _ => trivial

theorem semiAt_isPin (x : ℝ) : IsPin hWin (semiAt x) := by
  unfold semiAt; rw [semi_scale (Real.exp_pos x)]
  refine scale_pin semi_isPin ae_ne_semi (Real.exp_pos x) fun w hw => ?_
  have hw' : 0 < w.im := hw
  show 0 < (((Real.exp x : ℝ) : ℂ) * w).im
  rw [Complex.im_ofReal_mul]; exact mul_pos (Real.exp_pos x) hw'

theorem log_scale {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Real.posLog ‖(r : ℂ)⁻¹ * z‖ + Real.log r = Real.log (max ‖z‖ r) := by
  rw [Real.posLog_eq_log_max_one (norm_nonneg _), ← Real.log_mul (by positivity) hr.ne', norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, max_mul_of_nonneg _ _ hr.le, one_mul, max_comm]
  congr 2; field_simp

theorem pot_circAt (x : ℝ) (z : ℂ) : pot kerC (circAt x) z = -(1 * Real.log (max ‖z‖ (Real.exp x))) := by
  unfold circAt
  rw [circ_scale, (scale_int ae_ne int_circ (Real.exp_pos x) z).2, pot_circ, ← log_scale (Real.exp_pos x)]
  ring

theorem pot_semiAt (x : ℝ) (z : ℂ) : pot kerH (semiAt x) z = -(2 * Real.log (max ‖z‖ (Real.exp x))) := by
  have h := pot_kerH_semi (((Real.exp x : ℝ) : ℂ)⁻¹ * z)
  rw [pot_kerH int_semi] at h
  have e : star (((Real.exp x : ℝ) : ℂ)⁻¹ * z) = ((Real.exp x : ℝ) : ℂ)⁻¹ * star z := by
    simp [-Complex.ofReal_exp]
  rw [e] at h
  rw [pot_kerH (semiAt_isPin x).int]
  unfold semiAt
  rw [semi_scale (Real.exp_pos x), (scale_int ae_ne_semi int_semi (Real.exp_pos x) z).2,
    (scale_int ae_ne_semi int_semi (Real.exp_pos x) (star z)).2, ← log_scale (Real.exp_pos x)]
  linarith

theorem norm_circAt (x : ℝ) : ∀ᵐ w ∂circAt x, ‖w‖ = Real.exp x := by
  unfold circAt; rw [circ_scale]
  refine (ae_map_iff (measurable_mulr _).aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).2 ?_
  filter_upwards [ae_circ] with w hw
  rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), mul_one]

theorem norm_semiAt (x : ℝ) : ∀ᵐ w ∂semiAt x, ‖w‖ = Real.exp x := by
  unfold semiAt; rw [semi_scale (Real.exp_pos x)]
  refine (ae_map_iff (measurable_mulr _).aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).2 ?_
  filter_upwards [semi_norm] with w hw
  rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), mul_one]

end MoT.S03F3
