import IGBlueprint.Lib.N4_1AmbientPhysicalBankGrid
import IGBlueprint.Lib.N4_1AmbientRecordPassiveRead
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget

/-! All physical grid quantities are Borel reads of the two frozen
physical records. The active chart is read only at fixed physical
probe points, with zero on swallowed points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

def ambientRecordLiveForward {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) : ℂ :=
  ambientLiveForward (fun t d => (R d).2 t) d z (R d).1.toNNReal

set_option maxHeartbeats 200000 in
theorem ambient_record_live_forward_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (z : ℂ) :
    Measurable (fun d => ambientRecordLiveForward R d z) := by
  trace "start"
  let W (t : ℝ≥0) (d : Y) := (R d).2 t
  let T (d : Y) := (R d).1.toNNReal
  trace "lets"
  have hm (t : ℝ≥0) : Measurable (W t) := (measurable_pi_apply t).comp hR.snd
  trace "hm"
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hR.fst
  trace "ht"
  have hF := ambient_live_forward_joint hm hRc
  trace "hf"
  have hmap : Measurable (fun d : Y => ((T d:ℝ),(z,d))) :=
    (NNReal.continuous_coe.measurable.comp hT).prodMk (measurable_const.prodMk measurable_id)
  trace "hmap"
  change Measurable (fun d => ambientLiveForward W d z (T d))
  trace "change"
  exact hF.comp hmap
  done


end IGBlueprint.Lib.N4_1
