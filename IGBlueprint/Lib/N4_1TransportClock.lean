import IGBlueprint.Lib.N4_1TransportAC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Transfer an integrable velocity to the image clock. This uses the
one-dimensional Jacobian both for the value and for absolute integrability.
No continuity of the target velocity at collisions is assumed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem transfer_velocity {T : ℝ} {s a x g : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn s (Icc 0 T)) (h0 : s 0 = 0)
    (hs : ∀ t ∈ Ioo 0 T, HasDerivAt s (a t ^ 2) t)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt x (a t ^ 2 * g (s t)) t) :
    IntervalIntegrable g volume 0 (s T) ∧
      ∀ t ∈ Icc 0 T, x t = x 0 + ∫ u in (0 : ℝ)..s t, g u := by
  obtain ⟨hi,he⟩ := integrate_real_velocity (g := fun t => a t ^ 2 * g (s t)) hT hx hd
  have hm : MonotoneOn s (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun t ht => (hs t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hs t ht).deriv]
      exact sq_nonneg _
  have hlast := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  constructor
  · have e : (0 : ℝ) ≤ s T := h0 ▸ hlast
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le e]
    rw [← h0]
    apply (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg
      (g := g) hc hs (fun t _ => sq_nonneg (a t)) hT).mp
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hi
  · intro t ht
    have hc' : ContinuousOn s (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact hc.mono (Icc_subset_Icc_right ht.2)
    have hs' : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt s (a u ^ 2) u := by
      rw [min_eq_left ht.1,max_eq_right ht.1]
      exact fun u hu => hs u ⟨hu.1,hu.2.trans_le ht.2⟩
    have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (g := g) hc' hs' (fun u _ => sq_nonneg (a u))
    simp only [smul_eq_mul,Function.comp_apply,h0] at h
    rw [he t ht,h]

end IGBlueprint.Lib.N4_1
