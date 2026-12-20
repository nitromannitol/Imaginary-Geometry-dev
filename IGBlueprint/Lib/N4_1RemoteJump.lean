import IGBlueprint.Lib.N4_1JumpBound

/-! A remote jump needs no matching partner. The argument relative
to its constant bank is controlled by the reciprocal horizontal gap. -/
set_option autoImplicit false
noncomputable section
open Set Complex
open scoped Real
namespace IGBlueprint.Lib.N4_1

theorem arg_bound_right_half {δ : ℝ} {z : ℂ} (hd : 0 < δ) (h : δ ≤ z.re) :
    |arg z| ≤ δ⁻¹ * |z.im| := by
  let S := {w : ℂ | δ ≤ w.re}
  have hc : Convex ℝ S := convex_halfSpace_ge (f := fun w : ℂ => w.re) reLm.isLinear δ
  have hder (w : ℂ) (hw : w ∈ S) : HasDerivAt log w⁻¹ w :=
    Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (hd.trans_le hw)))
  have hbd (w : ℂ) (hw : w ∈ S) : ‖w⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (hd.trans_le ((show δ ≤ w.re from hw).trans (re_le_norm _))) hd).mpr
      ((show δ ≤ w.re from hw).trans (re_le_norm _))
  rw [← log_im]
  exact im_bound_from_base (u := log) (g := fun w => w⁻¹) hc (z := z) h h
    (by rw [log_im,arg_ofReal_of_nonneg (hd.le.trans h)]) hder hbd

theorem remote_left_bound {δ x : ℝ} {z : ℂ} (hd : 0 < δ) (h : x + δ ≤ z.re) :
    |arg (z-x)| ≤ δ⁻¹ * |z.im| := by
  simpa only [sub_im,ofReal_im,sub_zero] using
    arg_bound_right_half (z := z-x) hd (by rw [sub_re,ofReal_re]; linarith)

theorem remote_right_bound {δ x : ℝ} {z : ℂ} (hd : 0 < δ) (h : z.re + δ ≤ x)
    (hz : 0 < z.im) :
    |π - arg (z-x)| ≤ δ⁻¹ * |z.im| := by
  have hp : 0 < (z-x).im := by simpa using hz
  have hle := arg_bound_right_half (z := -(z-x)) hd (by rw [neg_re,sub_re,ofReal_re]; linarith)
  rw [arg_neg_eq_arg_sub_pi_of_im_pos hp,abs_sub_comm,neg_im,abs_neg,sub_im,ofReal_im,sub_zero] at hle
  exact hle

end IGBlueprint.Lib.N4_1
