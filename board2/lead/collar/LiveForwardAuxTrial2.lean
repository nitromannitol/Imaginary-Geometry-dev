import IGBlueprint.Lib.N4_1AmbientFlowMeasurable
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem measurable_eval_at_time {Y : Type} [MeasurableSpace Y]
    {F : ℝ × (ℂ × Y) → ℂ} (hF : Measurable F) {T : Y → ℝ≥0} (hT : Measurable T) (z : ℂ) :
    Measurable (fun d => F ((T d:ℝ),(z,d))) := by
  exact hF.comp ((NNReal.continuous_coe.measurable.comp hT).prodMk (measurable_const.prodMk measurable_id))

set_option maxHeartbeats 3000000 in
theorem ambient_live_forward_at_measurable {Y : Type} [MeasurableSpace Y]
    {W : ℝ≥0 → Y → ℝ} {T : Y → ℝ≥0}
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ d, Continuous (W · d))
    (hT : Measurable T) (z : ℂ) :
    Measurable (fun d => ambientLiveForward W d z (T d)) := by
  have he : Measurable (fun p : ℝ × (ℂ × Y) => ambientLiveForward W p.2.2 p.2.1 p.1) :=
    ambient_live_forward_joint hWm hWc
  exact measurable_eval_at_time he hT z

def ambientRecordLiveForward {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) : ℂ :=
  ambientLiveForward (fun t d => (R d).2 t) d z (R d).1.toNNReal

theorem ambient_record_live_forward_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (z : ℂ) :
    Measurable (fun d => ambientRecordLiveForward R d z) :=
  ambient_live_forward_at_measurable
    (W:=fun t d => (R d).2 t) (T:=fun d => (R d).1.toNNReal)
    (fun t => (measurable_pi_apply t).comp hR.snd) hRc (ENNReal.measurable_toNNReal.comp hR.fst) z

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.ambient_live_forward_at_measurable
#print axioms IGBlueprint.Lib.N4_1.ambient_record_live_forward_measurable
