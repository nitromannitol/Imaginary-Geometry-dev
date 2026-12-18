import IGBlueprint.Lib.N4_1DriverCorrection

/-! A jump shared by the two charts contributes the argument of a
nonvanishing divided difference. The upper half-plane fixes the
branch, including for a mark that has fused with the driver. -/

set_option autoImplicit false
noncomputable section
open Set Complex Metric Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N4_1

theorem log_ratio_upper {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) :
    u / v ∈ slitPlane ∧ log (u / v) = log u - log v := by
  have h₁ := arg_nonneg_iff.mpr hu.le
  have h₂ := arg_nonneg_iff.mpr hv.le
  have h₃ := arg_lt_pi_iff.mpr (Or.inr hu.ne')
  have h₄ := arg_lt_pi_iff.mpr (Or.inr hv.ne')
  have hnu : u ≠ 0 := fun he => hu.ne' (by rw [he]; rfl)
  have hnv : v ≠ 0 := fun he => hv.ne' (by rw [he]; rfl)
  have e : log (u / v) = log u - log v := by
    have h := log_exp (x := log u - log v)
      (by rw [sub_im,log_im,log_im]; linarith)
      (by rw [sub_im,log_im,log_im]; linarith)
    rwa [exp_sub,exp_log hnu,exp_log hnv] at h
  refine ⟨mem_slitPlane_iff_arg.mpr ⟨?_,div_ne_zero hnu hnv⟩,e⟩
  rw [← log_im,e,sub_im,log_im,log_im]
  linarith

theorem shared_jump {f : ℂ → ℂ} {v z : ℂ} (hz : v.im < z.im)
    (hf : (f v).im < (f z).im) :
    dslope f v z ∈ slitPlane ∧
    (log (dslope f v z)).im = arg (f z - f v) - arg (z-v) := by
  have hn : z ≠ v := fun h => hz.ne (congrArg im h.symm)
  rw [dslope_of_ne _ hn,slope_def_field]
  obtain ⟨h,e⟩ := log_ratio_upper (u := f z - f v) (v := z-v)
    (by rw [sub_im]; exact sub_pos.mpr hf) (by rw [sub_im]; exact sub_pos.mpr hz)
  exact ⟨h,by rw [e,sub_im,log_im,log_im]⟩

theorem deriv_shared_jump {O : Set ℂ} {v z : ℂ} {f : ℂ → ℂ}
    (ho : IsOpen O) (hf : DifferentiableOn ℂ f O) (hi : InjOn f O)
    (hv : v ∈ O) (hz : z ∈ O) (hs : dslope f v z ∈ slitPlane) :
    HasDerivAt (fun w => log (dslope f v w)) (driverCorrection f z v) z := by
  by_cases h : z = v
  · subst z
    have hd := (Complex.differentiableOn_dslope (ho.mem_nhds hv)).mpr hf
    have he := (hd.differentiableAt (ho.mem_nhds hv)).hasDerivAt.clog hs
    simpa only [driverCorrection,dslope_same] using he
  · have hn : f z ≠ f v := fun e => h (hi hz hv e)
    rw [correction_off h hn]
    rw [dslope_of_ne _ h,slope_def_field] at hs
    apply (hasDerivAt_logRatio (hf.differentiableAt (ho.mem_nhds hz)) h hn hs).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h] with w hw
    rw [dslope_of_ne _ hw,slope_def_field]

end IGBlueprint.Lib.N4_1
