import IGBlueprint.Lib.N24_3CircleOrientation
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Principal arguments in the right half-plane subtract without
a turn correction, including when the arguments approach the two
sides of a circle mark. -/
theorem right_half_arg_div {a b : ℂ} (ha : 0< a.re) (hb : 0< b.re) :
    (a/b).arg=a.arg-b.arg := by
  have ha0 : a≠0 := fun h=>by rw [h,Complex.zero_re] at ha;exact (lt_irrefl _ ha)
  have hb0 : b≠0 := fun h=>by rw [h,Complex.zero_re] at hb;exact (lt_irrefl _ hb)
  have ha' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have hb' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  have hbn : b.arg≠Real.pi := by
    intro h
    rw [h,abs_of_pos Real.pi_pos] at hb'
    linarith [Real.pi_pos]
  have hsum : a.arg+b⁻¹.arg∈Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_inv,if_neg hbn]
    obtain ⟨ha1,ha2⟩ := abs_lt.1 ha'
    obtain ⟨hb1,hb2⟩ := abs_lt.1 hb'
    exact ⟨by linarith,by linarith⟩
  rw [div_eq_mul_inv,Complex.arg_mul ha0 (inv_ne_zero hb0) hsum,Complex.arg_inv,if_neg hbn]
  ring

/-- The singular factor in a Poisson word has a smooth harmonic
difference at its transformed mark. The divided difference
removes the zero and the positive oriented derivative fixes the
principal argument locally. This works separately for each
factor, hence also for coinciding marks. -/
theorem poisson_mark_difference_extension {F : ℂ→ℂ} {U : Set ℂ}
    (hU : IsOpen U) {y : ℂ} (hyU : y∈U)
    (hy : ‖y‖=1) (hFy : ‖F y‖=1)
    (hFd : DifferentiableOn ℂ F U)
    (hFD : MapsTo F (D∩U) D)
    {d : ℝ} (hd : 0< d) (hder : deriv F y=(d:ℂ)*(F y/y)) :
    ∃ r>0,ball y r⊆U ∧ ∃ m : ℂ→ℝ,
      InnerProductSpace.HarmonicOnNhd m (ball y r) ∧
      EqOn m (fun z=>(1-F z/F y).arg-(1-z/y).arg) (D∩ball y r) := by
  have hy0 : y≠0 := norm_pos_iff.1 (by rw [hy];norm_num)
  have hFy0 : F y≠0 := norm_pos_iff.1 (by rw [hFy];norm_num)
  let P := fun z=>y/F y*dslope F y z
  have hPd : DifferentiableOn ℂ P U :=
    ((Complex.differentiableOn_dslope (hU.mem_nhds hyU)).2 hFd).const_mul _
  have hPy : P y=(d:ℂ) := by
    dsimp [P]
    rw [dslope_same,hder]
    field_simp [hy0,hFy0]
  have hPr : 0<(P y).re := by rw [hPy,Complex.ofReal_re];exact hd
  have hev : ∀ᶠ z in 𝓝 y,0<(P z).re :=
    ((Complex.continuous_re.continuousAt.comp
      (hPd.differentiableAt (hU.mem_nhds hyU)).continuousAt).eventually
        (Ioi_mem_nhds hPr))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1
    (hev.and (hU.mem_nhds hyU))
  have hBU : ball y r⊆U := fun z hz=>(hsub hz).2
  let m := fun z=>(Complex.log (P z)).im
  have hmd : DifferentiableOn ℂ (fun z=>Complex.log (P z)) (ball y r) :=
    (hPd.mono hBU).clog fun z hz=>Complex.mem_slitPlane_iff.2 (Or.inl (hsub hz).1)
  refine ⟨r,hr,hBU,m,fun z hz=>(hmd.analyticOnNhd isOpen_ball z hz).harmonicAt_im,?_⟩
  intro z hz
  have hz0 : z≠y := by
    intro he
    have hh := mem_ball_zero_iff.1 hz.1
    rw [he,hy] at hh
    exact (lt_irrefl _ hh)
  have hratio : P z=(1-F z/F y)/(1-z/y) := by
    dsimp [P]
    rw [dslope_of_ne _ hz0,slope_def_field]
    have hn : 1-z/y≠0 := by
      intro he
      have h := sub_eq_zero.mp he
      have h' := (eq_div_iff hy0).1 h
      exact hz0 (by simpa using h'.symm)
    field_simp [hy0,hFy0,sub_ne_zero.mpr hz0,hn] <;> ring
  have hzF := hFD ⟨hz.1,hBU hz.2⟩
  have hr1 : 0<(1-F z/F y).re := by
    have h := Complex.re_le_norm (F z/F y)
    rw [norm_div,hFy,div_one] at h
    simp only [Complex.sub_re,Complex.one_re]
    linarith [mem_ball_zero_iff.1 hzF]
  have hr2 : 0<(1-z/y).re := by
    have h := Complex.re_le_norm (z/y)
    rw [norm_div,hy,div_one] at h
    simp only [Complex.sub_re,Complex.one_re]
    linarith [mem_ball_zero_iff.1 hz.1]
  change (Complex.log (P z)).im=_
  rw [Complex.log_im,hratio,right_half_arg_div hr1 hr2]

end IGBlueprint.Lib.N24_3
