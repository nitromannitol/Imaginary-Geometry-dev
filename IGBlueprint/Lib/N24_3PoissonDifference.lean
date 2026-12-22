import IGBlueprint.Lib.N24_3PoissonJump
import IGBlueprint.Lib.N24_3BankHeight

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- At every circle point the difference of a matched Poisson jump has a
harmonic extension, including the mark itself and either side of it. -/
theorem poisson_difference_at_circle {F : ℂ→ℂ} {A : Set ℂ}
    (hA : IsOpen A) {y z : ℂ} (hzA : z∈A) (hyA : y∈A)
    (hy : ‖y‖=1) (hz : ‖z‖=1) (hFy : ‖F y‖=1) (hFz : ‖F z‖=1)
    (hFd : DifferentiableOn ℂ F A) (hFI : InjOn F A)
    (hFD : MapsTo F (D∩A) D)
    (hder : ∃ d : ℝ,0<d∧deriv F y=(d:ℂ)*(F y/y)) :
    ∃ r>0,ball z r⊆A ∧ ∃ m : ℂ→ℝ,
      InnerProductSpace.HarmonicOnNhd m (ball z r) ∧
      EqOn m (fun w=>(1-F w/F y).arg-(1-w/y).arg) (D∩ball z r) := by
  by_cases he : z=y
  · subst z
    obtain ⟨d,hd,hder⟩ := hder
    exact poisson_mark_difference_extension hA hyA hy hFy hFd hFD hd hder
  have hy0 : y≠0 := norm_pos_iff.1 (by rw [hy];norm_num)
  have hFy0 : F y≠0 := norm_pos_iff.1 (by rw [hFy];norm_num)
  have hne : F z≠F y := fun h=>he (hFI hzA hyA h)
  have hpos {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hab : a≠b) : 0<(1-a/b).re := by
    have hb0 : b≠0 := norm_pos_iff.1 (by rw [hb];norm_num)
    have hn : ‖a/b‖=1 := by rw [norm_div,ha,hb,div_one]
    have hle := Complex.re_le_norm (a/b)
    rw [hn] at hle
    have hlt : (a/b).re<1 := by
      by_contra hh
      have hEq : (a/b).re=1 := le_antisymm hle (not_lt.mp hh)
      have hsq := Complex.normSq_eq_norm_sq (a/b)
      rw [hn,Complex.normSq_apply,hEq] at hsq
      have him : (a/b).im=0 := by nlinarith
      have hOne : a/b=1 := Complex.ext (by simpa using hEq) (by simpa using him)
      exact hab ((div_eq_iff hb0).1 hOne |>.trans (one_mul b))
    simpa only [Complex.sub_re,Complex.one_re,sub_pos] using hlt
  have h1 := hpos hFz hFy hne
  have h2 := hpos hz hy he
  have hc := (hFd.differentiableAt (hA.mem_nhds hzA)).continuousAt
  have hC1 : ContinuousAt (fun w=>(1-F w/F y).re) z :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.sub (hc.div_const _))
  have hC2 : ContinuousAt (fun w : ℂ=>(1-w/y).re) z :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.sub (continuousAt_id.div_const _))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1
    ((hC1.eventually (Ioi_mem_nhds h1)).and ((hC2.eventually (Ioi_mem_nhds h2)).and (hA.mem_nhds hzA)))
  have hB : ball z r⊆A := fun w hw=>(hsub hw).2.2
  have hD1 : DifferentiableOn ℂ (fun w=>Complex.log (1-F w/F y)) (ball z r) :=
    ((differentiableOn_const _).sub ((hFd.mono hB).div_const _)).clog fun w hw=>
      Complex.mem_slitPlane_iff.2 (Or.inl (hsub hw).1)
  have hD2 : DifferentiableOn ℂ (fun w : ℂ=>Complex.log (1-w/y)) (ball z r) :=
    ((differentiableOn_const _).sub (differentiableOn_id.div_const _)).clog fun w hw=>
      Complex.mem_slitPlane_iff.2 (Or.inl (hsub hw).2.1)
  refine ⟨r,hr,hB,fun w=>(Complex.log (1-F w/F y)-Complex.log (1-w/y)).im,?_ ,?_⟩
  · intro w hw
    exact ((hD1.sub hD2).analyticOnNhd isOpen_ball w hw).harmonicAt_im
  · intro w hw
    dsimp only
    rw [Complex.sub_im,Complex.log_im,Complex.log_im]

end IGBlueprint.Lib.N24_3
