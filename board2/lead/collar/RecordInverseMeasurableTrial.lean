import InteractingSLE.Spec.Supplement.GW2LaterMeas
import QuantumZipper.Proofs.Zipper.JointModDet

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.Theorem14.GW2Later QuantumZipper.RegCont QuantumZipper.RegUnif

/-- The inverse map of a continuous rooted recorded driver, evaluated
at a measurable finite stopped capacity, is jointly Borel on H. -/
set_option maxHeartbeats 1200000 in
theorem measurable_record_inverse_H {Y : Type} [MeasurableSpace Y]
    {W : Y → ℝ≥0 → ℝ} {T : Y → ℝ≥0}
    (hWm : ∀ t,Measurable (fun d => W d t)) (hWc : ∀ d,Continuous (W d))
    (hW0 : ∀ d,W d 0=0) (hT : Measurable T) :
    Measurable (fun p : {z : ℂ // z∈H} × Y =>
      fwdMapInv (fun r : ℝ => W p.2 r.toNNReal) (T p.2) p.1) := by
  have hc (d : Y) : Continuous fun t : ℝ≥0 => (fun r : ℝ => W d r.toNNReal) t := by
    simpa only [Real.toNNReal_coe] using hWc d
  have hWc' (d : Y) : Continuous (fun r : ℝ => W d r.toNNReal) := (hWc d).comp continuous_real_toNNReal
  have hW0' (d : Y) : (fun r : ℝ => W d r.toNNReal) 0=0 := by simpa using hW0 d
  have hfix (z : {z : ℂ // z∈H}) (d : Y) : Continuous (fun t : ℝ≥0 =>
      fwdMapInv (fun r : ℝ => W d r.toNNReal) t z) := by
    apply continuous_iff_continuousAt.2
    intro t
    have h := continuousOn_fwdMapInv_time (hWc' d) (hW0' d) (T:=(t:ℝ)+1) z.2
    have hm : ContinuousOn (fun t : ℝ≥0 => fwdMapInv (fun r : ℝ => W d r.toNNReal) t z) (Iio (t+1)) :=
      h.comp NNReal.continuous_coe.continuousOn (fun u hu => ⟨u.coe_nonneg,by exact_mod_cast hu.le⟩)
    exact hm.continuousAt (isOpen_Iio.mem_nhds (lt_add_one t))
  have hm (z : {z : ℂ // z∈H}) : Measurable (fun d =>
      fwdMapInv (fun r : ℝ => W d r.toNNReal) (T d) z) := by
    have h := measurable_uncurry_of_continuous_of_measurable (hfix z)
      (fun t : ℝ≥0 => measurable_fwdMapInv_apply hWm hWc hW0 t.coe_nonneg z)
    exact h.comp (hT.prodMk measurable_id)
  have hzcont (d : Y) : Continuous (fun z : {z : ℂ // z∈H} =>
      fwdMapInv (fun r : ℝ => W d r.toNNReal) (T d) z) :=
    ((isConformalBijection_fwdMapInv (hWc' d) (hW0' d) (T d).coe_nonneg).1.continuousOn).restrict
  exact measurable_uncurry_of_continuous_of_measurable hzcont hm

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.measurable_record_inverse_H
