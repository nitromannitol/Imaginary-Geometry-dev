import InteractingSLE.Foundations.Loewner.HullBasic
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! Changing the target to a point in a free real boundary interval turns
the complement of a local simply connected domain into a bounded hull.
This is the geometric prerequisite of the conformal-image rate theorem. -/
set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex
open InteractingSLE QuantumZipper

namespace IGBlueprint.Lib.N4_1

def anchorMap (a : ℝ) (z : ℂ) : ℂ := -(z - a)⁻¹

def anchorInv (a : ℝ) (z : ℂ) : ℂ := a - z⁻¹

private theorem neg_inv_upper {z : ℂ} (hz : z ∈ H) : -z⁻¹ ∈ H := by
  have h : 0 < z.im := hz
  have hn : z ≠ 0 := fun e => by rw [e,zero_im] at h; exact lt_irrefl _ h
  change 0 < (-z⁻¹).im
  rw [neg_im,inv_im,neg_div,neg_neg]
  exact div_pos h (normSq_pos.2 hn)

theorem anchorMap_upper (a : ℝ) : MapsTo (anchorMap a) H H := by
  intro z hz
  apply neg_inv_upper
  change 0 < (z - (a : ℂ)).im
  change 0 < z.im at hz
  simpa only [sub_im,ofReal_im,sub_zero] using hz

theorem anchorInv_upper (a : ℝ) : MapsTo (anchorInv a) H H := by
  intro z hz
  have h := neg_inv_upper hz
  change 0 < (-z⁻¹).im at h
  change 0 < ((a : ℂ)-z⁻¹).im
  simpa only [neg_im,sub_im,ofReal_im,zero_sub] using h

theorem anchorInv_anchorMap (a : ℝ) (z : ℂ) : anchorInv a (anchorMap a z) = z := by
  unfold anchorInv anchorMap
  rw [neg_inv,inv_inv]
  ring

theorem anchorMap_anchorInv (a : ℝ) (z : ℂ) : anchorMap a (anchorInv a z) = z := by
  unfold anchorMap anchorInv
  rw [show (a : ℂ)-z⁻¹-a = -z⁻¹ by ring]
  simp only [neg_inv,inv_inv,neg_neg]

theorem anchorMap_injective (a : ℝ) : Function.Injective (anchorMap a) :=
  (show Function.LeftInverse (anchorInv a) (anchorMap a) from anchorInv_anchorMap a).injective

theorem anchorMap_differentiableOn (a : ℝ) : DifferentiableOn ℂ (anchorMap a) H := by
  intro z hz
  have hn : z-(a : ℂ) ≠ 0 := by
    intro he
    have h : 0 < z.im := hz
    rw [sub_eq_zero.1 he,ofReal_im] at h
    exact lt_irrefl _ h
  exact (((differentiableAt_id.sub_const (a : ℂ)).inv hn).neg).differentiableWithinAt

theorem anchorMap_hull {D : Set ℂ} (hD : D ⊆ H) (hDo : IsOpen D)
    (hDc : IsSimplyConnected D) {a r : ℝ} (hr : 0 < r)
    (hball : ball (a : ℂ) r ∩ H ⊆ D) :
    IsHPHull (H \ anchorMap a '' D) := by
  let E := anchorMap a '' D
  have hEH : E ⊆ H := by
    rintro z ⟨x,hx,rfl⟩
    exact anchorMap_upper a (hD hx)
  have hE : H \ (H \ E) = E := by rw [sdiff_sdiff_cancel_left hEH]
  have hφd := (anchorMap_differentiableOn a).mono hD
  have hφi := (anchorMap_injective a).injOn (s := D)
  have hφ : SupercriticalConformalCovariance.IsConformalBijection (anchorMap a) D E :=
    ⟨hφd,hφi.bijOn_image⟩
  refine ⟨sdiff_subset,?_,?_,?_⟩
  · apply isBounded_iff_forall_norm_le.2
    refine ⟨r⁻¹,fun z hz => ?_⟩
    by_contra! hgt
    have hz0 : z ≠ 0 := fun he => by
      have h : 0 < z.im := hz.1
      rw [he,zero_im] at h
      exact lt_irrefl _ h
    have hnorm : ‖z‖⁻¹ < r := by
      have h := inv_lt_inv₀ (norm_pos_iff.2 hz0) (inv_pos.2 hr) |>.2 hgt
      rwa [inv_inv] at h
    have hb : anchorInv a z ∈ ball (a : ℂ) r := by
      rw [mem_ball,dist_eq_norm]
      unfold anchorInv
      rw [show (a : ℂ)-z⁻¹-a = -z⁻¹ by ring,norm_neg,norm_inv]
      exact hnorm
    exact hz.2 ⟨anchorInv a z,hball ⟨hb,anchorInv_upper a hz.1⟩,anchorMap_anchorInv a z⟩
  · rw [hE]
    exact QuantumZipper.CA.isOpen_image_of_injOn' hDo hφd hφi
  · rw [hE]
    exact isSimplyConnected_of_isConformalBijection hDo hφ hDc

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.anchorMap_hull
