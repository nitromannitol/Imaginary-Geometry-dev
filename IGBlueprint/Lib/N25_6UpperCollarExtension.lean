import IGBlueprint.Lib.N25_6OpeningTransition
import IGBlueprint.Lib.N25_6RealCollarLift

set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
namespace IGBlueprint.Lib.N25_6
open scoped Classical
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Analytically glue the original upper-half-plane map to its
reflected launch ball. On closed caps whose flat lies in that ball,
injectivity follows from the increasing real wall and interior
injectivity, using their disjoint image sides. -/
theorem upper_collar_extension {f F : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H H)
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hFe : EqOn F f (ball 0 r∩H))
    (hFr : ∀ w∈ball 0 r,w.im=0→(F w).im=0)
    (hFd : ∀ w∈ball 0 r,w.im=0→∃ a:ℝ,0<a∧deriv F w=(a:ℂ)) :
    ∃ E : ℂ→ℂ, DifferentiableOn ℂ E (H∪ball 0 r)∧EqOn E f H∧EqOn E F (ball 0 r)∧
      StrictMonoOn (fun t:ℝ=>(E t).re) (Ioo (-r) r)∧
      ∀ K⊆H∪(Complex.ofReal '' Ioo (-r) r),InjOn E K := by
  let E (z:ℂ):=if z∈H then f z else F z
  have hEH : EqOn E f H := fun z hz=>if_pos hz
  have hEB : EqOn E F (ball 0 r) := by
    intro z hz
    by_cases h:z∈H
    · rw [show E z=f z from if_pos h];exact (hFe ⟨hz,h⟩).symm
    · exact if_neg h
  have hEd : DifferentiableOn ℂ E (H∪ball 0 r) := by
    intro z hz
    rcases hz with hz|hz
    · exact (((hf.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_H.mem_nhds hz) hEH)).differentiableAt.differentiableWithinAt
    · exact (((hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hEB)).differentiableAt.differentiableWithinAt
  have hB (t:ℝ) (ht:t∈Ioo (-r) r) : (t:ℂ)∈ball 0 r := by
    rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  have hreal (t:ℝ) (ht:t∈Ioo (-r) r) : (E t).im=0 := by
    rw [hEB (hB t ht)]
    exact hFr _ (hB t ht) (by simp)
  have hd (t:ℝ) (ht:t∈Ioo (-r) r) :
      HasDerivAt (fun u:ℝ=>(E u).re) (deriv F t).re t := by
    have h := (hF.differentiableAt (isOpen_ball.mem_nhds (hB t ht))).hasDerivAt.real_of_complex
    have he : (fun u:ℝ=>(E u).re)=ᶠ[𝓝 t] fun u=>(F u).re := by
      filter_upwards [continuous_ofReal.continuousAt.eventually
        (isOpen_ball.mem_nhds (hB t ht))] with u hu
      rw [hEB hu]
    exact h.congr_of_eventuallyEq he
  have hmono : StrictMonoOn (fun t:ℝ=>(E t).re) (Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hd t ht).deriv]
      obtain ⟨a,ha,h⟩:=hFd _ (hB t ht) (by simp)
      simpa [h] using ha
  refine ⟨E,hEd,hEH,hEB,hmono,?_⟩
  intro K hK u hu v hv he
  rcases hK hu with huH|⟨a,ha,rfl⟩
  · rcases hK hv with hvH|⟨b,hb,rfl⟩
    · exact hfi huH hvH ((hEH huH).symm.trans (he.trans (hEH hvH)))
    · have hh : 0<(f u).im := hfm huH
      rw [←hEH huH,he,hreal b hb] at hh
      exact (lt_irrefl 0 hh).elim
  · rcases hK hv with hvH|⟨b,hb,rfl⟩
    · have hh : 0<(f v).im := hfm hvH
      rw [←hEH hvH,←he,hreal a ha] at hh
      exact (lt_irrefl 0 hh).elim
    · exact congrArg Complex.ofReal (hmono.injOn ha hb (congrArg Complex.re he))

end IGBlueprint.Lib.N25_6
