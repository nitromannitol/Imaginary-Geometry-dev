import IGBlueprint.Lib.N24_3PoissonJump

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The transformed Poisson difference extends harmonically at
every circle access: the divided-difference argument handles the
marked point and the regular logarithms handle all other points. -/
theorem poisson_difference_local_extension {F : ℂ→ℂ} {U : Set ℂ}
    (hU : IsOpen U) {q a : ℂ} (hqU : q∈U) (haU : a∈U)
    (hq : ‖q‖=1) (ha : ‖a‖=1) (hFq : ‖F q‖=1) (hFa : ‖F a‖=1)
    (hFd : DifferentiableOn ℂ F U) (hFi : InjOn F U)
    (hFD : MapsTo F (D∩U) D)
    (hder : ∃ d : ℝ,0<d∧deriv F a=(d:ℂ)*(F a/a)) :
    ∃ r>0,ball q r⊆U ∧ ∃ m : ℂ→ℝ,
      InnerProductSpace.HarmonicOnNhd m (ball q r) ∧
      EqOn m (fun z=>(1-F z/F a).arg-(1-z/a).arg) (D∩ball q r) := by
  by_cases h : q=a
  · subst q
    obtain ⟨d,hd,hder⟩ := hder
    exact poisson_mark_difference_extension hU haU ha hFa hFd hFD hd hder
  have hFne : F q≠F a := fun he=>h (hFi hqU haU he)
  have hright {v w : ℂ} (hv : ‖v‖=1) (hw : ‖w‖=1) (hne : v≠w) :
      0<(1-v/w).re := by
    have hnorm : ‖v/w‖=1 := by rw [norm_div,hv,hw,div_one]
    have hle := Complex.re_le_norm (v/w)
    rw [hnorm] at hle
    by_contra h
    have he : (v/w).re=1 := by simp only [Complex.sub_re,Complex.one_re] at h;linarith
    have him : (v/w).im=0 := by
      have hsq := Complex.sq_norm (v/w)
      rw [hnorm,Complex.normSq_apply,he] at hsq
      exact mul_self_eq_zero.1 (by nlinarith)
    have heq : v/w=1 := Complex.ext he (by simpa using him)
    exact hne ((div_eq_one_iff_eq (norm_pos_iff.1 (by rw [hw];norm_num))).1 heq)
  let P (z : ℂ) := 1-F z/F a
  let Q (z : ℂ) := 1-z/a
  have hPd : DifferentiableOn ℂ P U := (differentiableOn_const _).sub (hFd.div_const _)
  have hQd : Differentiable ℂ Q := (differentiable_const _).sub (differentiable_id.div_const _)
  have hPq : P q∈Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hright hFq hFa hFne))
  have hQq : Q q∈Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (hright hq ha h))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 <|
    (((hPd.continuousOn q hqU).continuousAt (hU.mem_nhds hqU)).eventually
      (Complex.isOpen_slitPlane.mem_nhds hPq)).and ((hQd.continuous.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds hQq)).and (hU.mem_nhds hqU))
  have hRU : ball q r⊆U := fun z hz=>(hR hz).2.2
  have hdP := (hPd.mono hRU).clog (fun z hz=>(hR hz).1)
  have hdQ := hQd.differentiableOn.clog (fun z hz=>(hR hz).2.1)
  refine ⟨r,hr,hRU,fun z=>(Complex.log (P z)).im-(Complex.log (Q z)).im,
    fun z hz=>((hdP.analyticOnNhd isOpen_ball z hz).harmonicAt_im).sub
      ((hdQ.analyticOnNhd isOpen_ball z hz).harmonicAt_im),?_⟩
  intro z hz
  simp [P,Q,Complex.log_im]

end IGBlueprint.Lib.N24_3
