import IGBlueprint.Lib.N24_3ClosedArgument
import IGBlueprint.Lib.N21_3Coef

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The absolute combined argument of the actual normalized
exterior charts in the physical analytic coordinate window.
The physical chart relation is differentiated before rewriting
the logarithms as the regular reciprocal transition phase. -/
theorem actual_relative_phase {e e' : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (he' : reciprocalDisk (e'.trace t) t (e'.inv t))
    {A F : ℂ→ℂ} {a : ℂ→ℝ} {w : ℂ}
    (hw : w∈(puncDisc:Set ℂ)) (hAw : A w∈(puncDisc:Set ℂ))
    (hF : DifferentiableAt ℂ F (chart (e.inv s) w))
    (harg : ArgOf (a (F (chart (e.inv s) w))) (deriv F (chart (e.inv s) w))⁻¹)
    (hA : DifferentiableAt ℂ A w) (hAd : deriv A w≠0)
    (hEq : ∀ᶠ v in 𝓝 w,v∈(puncDisc:Set ℂ) ∧ A v∈(puncDisc:Set ℂ) ∧
      chart (e'.inv t) (A v)=F (chart (e.inv s) v)) :
    ArgOf (2*(extQ e' t (A w)-extQ e s w).im-
      (extL e' t (A w)-extL e s w).im+a (F (chart (e.inv s) w)))
      ((A w/w)^2/deriv A w) := by
  let x := chart (e.inv s) w
  have hx : x∈e.exterior s := chart_mem_exterior he hw
  have hxeq : chart (e'.inv t) (A w)=F x := (hEq.self_of_nhds).2.2
  have hFx : F x∈e'.exterior t := hxeq ▸ chart_mem_exterior he' hAw
  have hx0 : x≠0 := chart_ne_zero he (zero_mem_trace e s) hw
  have hFx0 : F x≠0 := by rw [←hxeq];exact chart_ne_zero he' (zero_mem_trace e' t) hAw
  have hFn : deriv F x≠0 := fun h=>harg.1 (by rw [h,inv_zero])
  have hC := isConformalBijection_chart he
  have hCd : DifferentiableAt ℂ (chart (e.inv s)) w :=
    hC.1.differentiableAt (isOpen_puncDisc.mem_nhds hw)
  have hCdn : deriv (chart (e.inv s)) w≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_puncDisc hC.1 hC.2.injOn hw
  have hwx : e.jCoord s x=w := jCoord_chart he hw
  have hAwx : e'.jCoord t (F x)=A w := by rw [←hxeq,jCoord_chart he' hAw]
  have hJ := hasDerivAt_jCoord he hx
  have hJ' := hasDerivAt_jCoord he' hFx
  have hJdn : deriv (e.jCoord s) x≠0 := by rw [hJ.deriv,hwx];exact inv_ne_zero hCdn
  have hchain' : deriv A w=deriv (e'.jCoord t) (F x)*deriv F x*deriv (chart (e.inv s)) w := by
    have hd := (hJ'.differentiableAt.hasDerivAt.comp w (hF.hasDerivAt.comp w hCd.hasDerivAt))
    have hsame : (fun v=>e'.jCoord t (F (chart (e.inv s) v)))=ᶠ[𝓝 w] A := by
      filter_upwards [hEq] with v hv
      rw [←hv.2.2,jCoord_chart he' hv.2.1]
    rw [(hd.congr_of_eventuallyEq hsame.symm).deriv]
    ring
  have hchain : deriv (e'.jCoord t) (F x)*deriv F x=
      deriv A (e.jCoord s x)*deriv (e.jCoord s) x := by
    rw [hwx,hchain',hJ.deriv,hwx]
    field_simp [hCdn]
  obtain ⟨hQ,hL⟩ := relative_exterior_log_chain he he' hx hFx hx0
    (by rw [hwx];exact hw.2) hJdn hFn (by rw [hwx];exact hAwx) hchain
  dsimp at hQ hL
  rw [hwx] at hQ hL
  have hQ' : extQ e' t (A w)-extQ e s w=
      e'.extLog t (fun v=>v*e'.jCoord t v/Real.exp t) (F x)-
      e.extLog s (fun v=>v*e.jCoord s v/Real.exp s) x := by
    rw [extQ,extQ,extDisc_of_ne _ hAw.2,extDisc_of_ne _ hw.2,hxeq]
  have hL' : extL e' t (A w)-extL e s w=
      e'.extLog t (fun v=> -v^2*deriv (e'.jCoord t) v/Real.exp t) (F x)-
      e.extLog s (fun v=> -v^2*deriv (e.jCoord s) v/Real.exp s) x := by
    rw [extL,extL,extDisc_of_ne _ hAw.2,extDisc_of_ne _ hw.2,hxeq]
  rw [hQ',hL']
  exact relative_combined_phase (Real.exp_pos _) hw.2 hAw.2 (div_ne_zero hFx0 hx0)
    hFn hAd harg hQ hL

end IGBlueprint.Lib.N24_3
