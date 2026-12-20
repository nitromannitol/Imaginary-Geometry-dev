import IGBlueprint.Lib.N2_2Green2
import QuantumZipper.Proofs.Thm11.ForwardClock

/-! The centered imaginary height tends to zero at every finite
swallowing time of a continuous driving path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green

theorem ambient_height_tendsto_swallow {W : ℝ → ℝ} (hW : Continuous W)
    {z : ℂ} (hz : z ∈ H) {σ : ℝ}
    (hσ : swallowTime W z = ENNReal.ofReal σ) :
    Tendsto (fun t => (fwdMap W t z).im) (𝓝[<] σ) (𝓝 0) := by
  have hσpos : 0 < σ := by
    have h := swallowTime_pos hW hz
    rw [hσ] at h
    exact ENNReal.ofReal_pos.1 h
  have halive {t : ℝ} (ht0 : 0 ≤ t) (ht : t < σ) : z ∈ H \ fwdHull W t :=
    mem_compl_hull hz (by rw [hσ,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0]; exact ht)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro c hc
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin] with t ht0 ht
    exact hc.trans (Ito.im_fwdMap_pos hW ht0.le (halive ht0.le ht) ⟨ht0.le,le_rfl⟩)
  · intro c hc
    obtain ⟨t,ht0,htσ,htc⟩ := FwdClock.exists_im_fwdMap_lt_of_swallowTime hW hz hσ hc
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds htσ),self_mem_nhdsWithin] with u hu hlt
    have hu0 : 0 ≤ u := ht0.trans hu.le
    have hm := (im_isForwardSol_le hW hz (Ito.isForwardSol_fwdMap_of_mem hW hu0 (halive hu0 hlt))).1
    exact (hm ⟨ht0,hu.le⟩ ⟨hu0,le_rfl⟩ hu.le).trans_lt htc

end IGBlueprint.Lib.N4_1
