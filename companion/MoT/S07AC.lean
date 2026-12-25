import InteractingSLE.Foundations.Topology.PathComplement
import MoT.S07AA

/-!
# Proof of 7.1 (c), and the compact hulls of 7.1 (a)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open QuantumZipper
open InteractingSLE (IsHPHull)
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S07A

variable {U : ℝ → ℝ} {s t : ℝ}

theorem continuous_revDrive (hU : Continuous U) (s t : ℝ) : Continuous (revDrive U s t) :=
  B2.continuous_vrev (by fun_prop) _

theorem revDrive_zero (hst : s ≤ t) : revDrive U s t 0 = 0 := B2.vrev_zero (sub_nonneg.2 hst)

/-- `F_{s,t}` is the reverse flow of the driver `Û` read backwards. -/
theorem FRev_eq_rev (z : ℂ) : FRev U s t z =
    revMap (fun v => revDrive U s t (t - s - v) - revDrive U s t (t - s)) (t - s) z := by
  refine ReverseFlow.revMap_congr_drive z fun v hv => ?_
  have h1 : t - s - v ∈ Icc 0 (t - s) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h2 : t - s ∈ Icc 0 (t - s) := ⟨hv.1.trans hv.2, le_rfl⟩
  rw [revDrive_of_mem h1, revDrive_of_mem h2, show t - (t - s - v) = s + v by ring,
    show t - (t - s) = s by ring]
  ring

theorem fwdMapInv_eq_FRev (hU : Continuous U) (hst : s ≤ t) :
    EqOn (fwdMapInv (revDrive U s t) (t - s)) (FRev U s t) H := fun z hz => by
  rw [FRev_eq_rev, UnzipInvariance.fwdMapInv_eq_revMap_timeRev _ (continuous_revDrive hU s t) (revDrive_zero hst)
    (sub_nonneg.2 hst) hz]

theorem image_FRev (hU : Continuous U) (hst : s ≤ t) :
    FRev U s t '' H = H \ fwdHull (revDrive U s t) (t - s) := by
  rw [← (fwdMapInv_eq_FRev hU hst).image_eq]
  exact RS.image_fwdMapInv_H (continuous_revDrive hU s t) (revDrive_zero hst) (sub_nonneg.2 hst)

theorem fwdMap_FRev (hU : Continuous U) (hst : s ≤ t) {z : ℂ} (hz : z ∈ H) :
    fwdMap (revDrive U s t) (t - s) (FRev U s t z) = z := by
  have hc := continuous_revDrive hU s t
  have h := (UnzipInvariance.fwdMap_revMap_timeRev_of_nonneg
    (fun v => revDrive U s t (t - s - v) - revDrive U s t (t - s)) (by fun_prop) (by simp)
    (sub_nonneg.2 hst) hz).2
  rw [← FRev_eq_rev] at h
  simpa only [sub_sub_cancel, sub_self, revDrive_zero hst, zero_sub, sub_neg_eq_add,
    sub_add_cancel] using h

theorem FRev_conformal (hU : Continuous U) (hst : s ≤ t) :
    IsConformalBijection (FRev U s t) H (H \ fwdHull (revDrive U s t) (t - s)) := by
  refine ⟨differentiableOn_revMap _ (cont_inc hU s) (sub_nonneg.2 hst), ?_⟩
  rw [← image_FRev hU hst]
  exact (injOn_revMap _ (cont_inc hU s) (sub_nonneg.2 hst)).bijOn_image

/-- `g_{s,t}` leaves out the hull of `F_{s,t}`, moved by `U_t`. -/
theorem gRev_conformal (hU : Continuous U) (hst : s ≤ t) :
    IsConformalBijection (gRev U s t) H
      (H \ (fun w : ℂ => w - U t) ⁻¹' fwdHull (revDrive U s t) (t - s)) := by
  obtain ⟨hd, hb⟩ := FRev_conformal hU hst
  refine ⟨(hd.comp (by fun_prop) fun z hz => mem_H_sub hz _).add_const _, fun z hz => ?_,
    fun z hz w hw h => ?_, fun w hw => ?_⟩
  · refine ⟨gRev_mem hU hst hz, ?_⟩
    simpa [gRev] using (hb.mapsTo (mem_H_sub hz (U s))).2
  · exact sub_left_injective (hb.injOn (mem_H_sub hz _) (mem_H_sub hw _) (add_right_cancel h))
  · obtain ⟨z, hz, hzw⟩ := hb.surjOn ⟨mem_H_sub hw.1 (U t), hw.2⟩
    exact ⟨z + U s, mem_H_add hz _, by simp [gRev, hzw]⟩

theorem isHPHull_shift (hU : Continuous U) (hst : s ≤ t) :
    IsHPHull ((fun w : ℂ => w - U t) ⁻¹' fwdHull (revDrive U s t) (t - s)) := by
  obtain ⟨h1, h2, h3, -⟩ :=
    InteractingSLE.isHPHull_fwdHull (continuous_revDrive hU s t) (sub_nonneg.2 hst)
  refine ⟨fun w hw => ?_, ?_, ?_, ?_⟩
  · simpa using mem_H_add (h1 hw) (U t)
  · obtain ⟨R, hR⟩ := h2.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := ((U t : ℝ) : ℂ)) (r := R)).subset fun w hw => ?_
    have := hR hw
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at this
  · have e : H \ (fun w : ℂ => w - U t) ⁻¹' fwdHull (revDrive U s t) (t - s) =
        (fun w : ℂ => w - U t) ⁻¹' (H \ fwdHull (revDrive U s t) (t - s)) := by
      ext w
      refine and_congr_left' ⟨fun h => mem_H_sub h _, fun h => ?_⟩
      simpa using mem_H_add h (U t)
    rw [e]
    exact h3.preimage (by fun_prop)
  · exact InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_H
      (gRev_conformal hU hst) InteractingSLE.isSimplyConnected_H

theorem gRev_im_sq (hU : Continuous U) (hst : s ≤ t) {z : ℂ} (hz : z ∈ H) :
    (gRev U s t z).im ^ 2 ≤ z.im ^ 2 + 4 * (t - s) := by
  have := TwoPoint.im_revMap_sq_le (cont_inc hU s) (mem_H_sub hz (U s)) (sub_nonneg.2 hst)
  simpa [gRev, FRev] using this

end MoT.S07A
