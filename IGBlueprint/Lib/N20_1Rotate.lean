import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.ArcFlow

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N20_1

theorem mem_D_rotate (c : ℝ) {z : ℂ} (hz : z ∈ D) : cis c * z ∈ D := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  exact mem_ball_zero_iff.2 (by simpa [norm_mul, norm_cis] using hz')

/-- Rotating both the driver and the initial point rotates the solution at every time. -/
theorem DiskSol.rotate {W : Angle} {t : ℝ≥0} {z : ℂ} {y : ℝ → ℂ}
    (h : DiskSol W t z y) (c : ℝ) :
    DiskSol (fun s => c + W s) t (cis c * z) (fun s => cis c * y s) := by
  refine ⟨congrArg (fun z => cis c * z) h.1, fun s hs => mem_D_rotate c (h.2.1 hs), fun s hs => ?_⟩
  have hangle : cis c * cis (-(c + W s.toNNReal)) = cis (-W s.toNNReal) := by
    rw [cis_mul_cis]
    congr 1
    ring
  refine ((h.2.2 s hs).const_mul (cis c)).congr_deriv ?_
  have he : cis c * y s * cis (-(c + W s.toNNReal)) = y s * cis (-W s.toNNReal) := by
    calc
      _ = y s * (cis c * cis (-(c + W s.toNNReal))) := by ring
      _ = _ := by rw [hangle]
  rw [he]
  ring

theorem radialDomain_rotate (W : Angle) (t : ℝ≥0) (c : ℝ) :
    radialDomain (fun s => c + W s) t = (fun z => cis c * z) '' radialDomain W t := by
  ext z
  constructor
  · rintro ⟨y, hy⟩
    have h := DiskSol.rotate hy (-c)
    have hW : (fun s : ℝ≥0 => -c + (c + W s)) = W := by
      funext s
      ring
    change DiskSol (fun s => -c + (c + W s)) t (cis (-c) * z) (fun s => cis (-c) * y s) at h
    rw [hW] at h
    refine ⟨cis (-c) * z, ⟨_, h⟩, ?_⟩
    change cis c * (cis (-c) * z) = z
    rw [← mul_assoc, cis_mul_cis, add_neg_cancel]
    simp [cis]
  · rintro ⟨z', ⟨y, hy⟩, rfl⟩
    exact ⟨_, DiskSol.rotate hy c⟩

theorem closure_radialDomain_rotate (W : Angle) (t : ℝ≥0) (c : ℝ) :
    closure (radialDomain (fun s => c + W s) t) = (fun z => cis c * z) '' closure (radialDomain W t) := by
  rw [radialDomain_rotate]
  have hne : cis c ≠ 0 := norm_pos_iff.1 (by rw [norm_cis]; exact zero_lt_one)
  exact ((Homeomorph.mulLeft₀ (cis c) hne).image_closure _).symm

/-- Covariance of the inverse map on the interior disk. -/
theorem radialInv_rotate {W : Angle} (hW : Continuous W) {t : ℝ≥0} {z : ℂ} (hz : z ∈ D) (c : ℝ) :
    radialInv (fun s => c + W s) t (cis c * z) = cis c * radialInv W t z := by
  obtain ⟨⟨y, hy⟩, hmap⟩ := radialInv_spec (hW.comp continuous_real_toNNReal).continuousOn hz
  have hrot := DiskSol.rotate hy c
  have hmaps : radialMap (fun s => c + W s) t (cis c * radialInv W t z) = cis c * z := by
    rw [radialMap_eq hrot, ← radialMap_eq hy, hmap]
  rw [← hmaps]
  exact radialInv_radialMap ⟨_, hrot⟩

/-- Radial tip rotation follows by taking the radial limits at the two driver points. -/
theorem radialTip_rotate {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hgen : diskGenerated W t) (c : ℝ) (hrot : diskGenerated (fun s => c + W s) t) :
    radialTip (fun s => c + W s) t = cis c * radialTip W t := by
  have h₁ := N20_1T.tendsto_radialInv_tip hrot
  have h₂ := (N20_1T.tendsto_radialInv_tip hgen).const_mul (cis c)
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  have hz : ((N20_1T.rho n : ℝ) : ℂ) * cis (W t) ∈ D := by
    exact mem_ball_zero_iff.2 (by
      simpa [norm_mul, norm_cis, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (N20_1T.rho_nonneg n)]
        using N20_1T.rho_lt_one n)
  change cis c * radialInv W t (((N20_1T.rho n : ℝ) : ℂ) * cis (W t)) =
    radialInv (fun s => c + W s) t (((N20_1T.rho n : ℝ) : ℂ) * cis (c + W t))
  rw [← cis_mul_cis, show ((N20_1T.rho n : ℝ) : ℂ) * (cis c * cis (W t)) =
    cis c * (((N20_1T.rho n : ℝ) : ℂ) * cis (W t)) by ring, radialInv_rotate hW hz]

end IGBlueprint.Lib.N20_1
