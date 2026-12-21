import IGBlueprint.Lib.N28_2RelativeAnnulusPhase
import IGBlueprint.Lib.N24_3RelativeLogChain
import IGBlueprint.Lib.N24_3ActualRelativePhase

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 N24_3

/-- The complex relative argument at the actual reflected disk
transition. The exponential simplifies to the strictly oriented
stretch factor on the unit circle. This identity uses the actual
normalized exterior logarithms, including their real parts. -/
theorem actual_annular_log_exp {e y : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hy : reciprocalDisk (y.trace t) t (y.inv t))
    {q : ℂ} {F A D₀ K : ℂ→ℂ} (hF0 : F 0=0)
    (hq : q∈(puncDisc:Set ℂ)) (hAq : A q∈(puncDisc:Set ℂ))
    (hF : DifferentiableAt ℂ F (chart (e.inv s) q))
    (hFn : deriv F (chart (e.inv s) q)≠0)
    (hDe : Complex.exp (D₀ (chart (e.inv s) q))=deriv F (chart (e.inv s) q))
    (hKe : Complex.exp (K (chart (e.inv s) q))=N4_2.dd F (chart (e.inv s) q) 0)
    (hA : DifferentiableAt ℂ A q)
    (hEq : ∀ᶠ v in 𝓝 q,v∈(puncDisc:Set ℂ) ∧ A v∈(puncDisc:Set ℂ) ∧
      chart (y.inv t) (A v)=F (chart (e.inv s) v)) :
    Complex.exp (extL y t (A q)-extL e s q-(extQ y t (A q)-extQ e s q)+
      D₀ (chart (e.inv s) q)-K (chart (e.inv s) q))=q*deriv A q/A q := by
  let x := chart (e.inv s) q
  have hx : x∈e.exterior s := chart_mem_exterior he hq
  have hxeq : chart (y.inv t) (A q)=F x := hEq.self_of_nhds.2.2
  have hFx : F x∈y.exterior t := hxeq ▸ chart_mem_exterior hy hAq
  have hx0 : x≠0 := chart_ne_zero he (zero_mem_trace e s) hq
  have hFx0 : F x≠0 := by rw [←hxeq];exact chart_ne_zero hy (zero_mem_trace y t) hAq
  have hC := isConformalBijection_chart he
  have hCd : DifferentiableAt ℂ (chart (e.inv s)) q := hC.1.differentiableAt (isOpen_puncDisc.mem_nhds hq)
  have hCdn : deriv (chart (e.inv s)) q≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_puncDisc hC.1 hC.2.injOn hq
  have hqx : e.jCoord s x=q := jCoord_chart he hq
  have hAqx : y.jCoord t (F x)=A q := by rw [←hxeq,jCoord_chart hy hAq]
  have hJ := hasDerivAt_jCoord he hx
  have hJ' := hasDerivAt_jCoord hy hFx
  have hJdn : deriv (e.jCoord s) x≠0 := by rw [hJ.deriv,hqx];exact inv_ne_zero hCdn
  have hChain' : deriv A q=deriv (y.jCoord t) (F x)*deriv F x*deriv (chart (e.inv s)) q := by
    have hd := hJ'.differentiableAt.hasDerivAt.comp q (hF.hasDerivAt.comp q hCd.hasDerivAt)
    have hsame : (fun v=>y.jCoord t (F (chart (e.inv s) v)))=ᶠ[𝓝 q] A := by
      filter_upwards [hEq] with v hv
      rw [←hv.2.2,jCoord_chart hy hv.2.1]
    rw [(hd.congr_of_eventuallyEq hsame.symm).deriv]
    ring
  have hChain : deriv (y.jCoord t) (F x)*deriv F x=
      deriv A (e.jCoord s x)*deriv (e.jCoord s) x := by
    rw [hqx,hChain',hJ.deriv,hqx]
    field_simp [hCdn]
  obtain ⟨hQ,hL⟩ := relative_exterior_log_chain he hy hx hFx hx0
    (by rw [hqx];exact hq.2) hJdn hFn (by rw [hqx];exact hAq.2)
    (by rw [hqx];exact hAqx) hChain
  dsimp at hQ hL
  rw [hqx] at hQ hL
  have hQ' : extQ y t (A q)-extQ e s q=
      y.extLog t (fun v=>v*y.jCoord t v/Real.exp t) (F x)-
      e.extLog s (fun v=>v*e.jCoord s v/Real.exp s) x := by
    rw [extQ,extQ,extDisc_of_ne _ hAq.2,extDisc_of_ne _ hq.2,hxeq]
  have hL' : extL y t (A q)-extL e s q=
      y.extLog t (fun v=> -v^2*deriv (y.jCoord t) v/Real.exp t) (F x)-
      e.extLog s (fun v=> -v^2*deriv (e.jCoord s) v/Real.exp s) x := by
    rw [extL,extL,extDisc_of_ne _ hAq.2,extDisc_of_ne _ hq.2,hxeq]
  change Complex.exp (extL y t (A q)-extL e s q-(extQ y t (A q)-extQ e s q)+D₀ x-K x)=_
  rw [Complex.exp_sub,Complex.exp_add,Complex.exp_sub,hQ',hL',hQ,hL,hDe,hKe,
    N4_2.dd,if_neg hx0,hF0,sub_zero,sub_zero]
  field_simp [Real.exp_ne_zero,hx0,hFx0,hq.2,hAq.2,hFn]
  <;> ring

end IGBlueprint.Lib.N28_2
