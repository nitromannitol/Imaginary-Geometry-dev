import IGBlueprint.Lib.N29_4TimeGeometry
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The actual maps and derivatives are jointly continuous in original
time and space on every fixed surviving domain. -/
theorem actual_joint_read {a : HalfPath} (ha : a.valid) (T : ℝ≥0) :
    Continuous (fun p : Iic T × a.exterior T => a.g p.1 p.2) ∧
    Continuous (fun p : Iic T × a.exterior T => deriv (a.g p.1) p.2) := by
  have hseq (p : Iic T × a.exterior T) (v : ℕ → Iic T × a.exterior T)
      (hv : Tendsto v atTop (𝓝 p)) :
      Tendsto (fun n => a.g (v n).1 (v n).2) atTop (𝓝 (a.g p.1 p.2)) ∧
      Tendsto (fun n => deriv (a.g (v n).1) (v n).2) atTop (𝓝 (deriv (a.g p.1) p.2)) := by
    have ht : Tendsto (fun n => ((v n).1 : ℝ≥0)) atTop (𝓝 (p.1 : ℝ≥0)) :=
      ((continuous_subtype_val.comp continuous_fst).tendsto p).comp hv
    have hz : Tendsto (fun n => ((v n).2 : ℂ)) atTop (𝓝 (p.2 : ℂ)) :=
      ((continuous_subtype_val.comp continuous_snd).tendsto p).comp hv
    have hsurv : (p.2 : ℂ) ∈ a.exterior p.1 := exterior_antitone ha p.1.2 p.2.2
    have hzw : Tendsto (fun n => ((v n).2 : ℂ)) atTop (𝓝[a.exterior p.1] (p.2 : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hz,Eventually.of_forall fun n => exterior_antitone ha p.1.2 (v n).2.2⟩
    have h := actual_kernel_seq ha p.1.2 ht (fun n => (v n).1.2)
    have hg : DifferentiableOn ℂ (a.g p.1) (a.exterior p.1) := by
      exact (exterior_eq_fill ha (p.1 : ℝ≥0)).symm ▸ (actual_mapOut ha p.1).1.1
    have hd := hg.deriv (exterior_open ha p.1)
    exact ⟨h.2.1.tendsto_comp (hg.continuousOn _ hsurv) hsurv hzw,
      h.2.2.tendsto_comp (hd.continuousOn _ hsurv) hsurv hzw⟩
  constructor <;> apply continuous_iff_continuousAt.2 <;> intro p <;> rw [ContinuousAt,tendsto_iff_seq_tendsto]
  · exact fun v hv => (hseq p v hv).1
  · exact fun v hv => (hseq p v hv).2

theorem actual_map_zero {a : HalfPath} (ha : a.valid) {z : ℂ} (hz : z ∈ H) : a.g 0 z = z := by
  have hext : a.exterior 0 = H := by rw [exterior_eq_fill ha]; unfold HalfPath.track; rw [N29_3.fillH_zero ha.2.1,sdiff_empty]
  have h := (n29_3 a ha).1 0
  unfold HalfPath.hydro at h
  rw [hext] at h
  exact N29_3E.localCoord_inverseOn_eq h hz

end IGBlueprint.Lib.N29_4
