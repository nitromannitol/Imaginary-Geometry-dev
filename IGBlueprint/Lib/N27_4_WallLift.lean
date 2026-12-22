import IGBlueprint.Lib.N27_4_SlitDefs

/-! The transition map of a cut is analytic with a continuous angle (Node 27.4, card 159). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem cutTransition_analytic {a : Stage} {s : ℝ≥0}
    (hh : IsHPHull (fillH (a.track s))) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hl : Lift H f α)
    (hf : MapsTo f H (H \ fillH (a.track s))) (x : ℝ) :
    let T := cutTransition a s f x
    DifferentiableOn ℂ T H ∧ InjOn T H ∧ MapsTo T H H ∧ Lift H T (postCutArg a s f α x) := by
  intro T
  have hm := (ConformalImage.isMapOut_mapOut hh).1
  have hL := (Restart.isCanonicalDerivLog_canonDerivLog hh).1
  have hadd : ∀ z ∈ H, z + (x : ℂ) ∈ H := fun z hz => add_real_mem_H (x := x) hz
  have hD : IsOpen (H \ fillH (a.track s)) := hh.isOpen
  have d1 : DifferentiableOn ℂ (fun z : ℂ => f (z + (x : ℂ))) H :=
    hd.comp (differentiable_id.add_const (x : ℂ)).differentiableOn hadd
  have m1 : MapsTo (fun z : ℂ => f (z + (x : ℂ))) H (H \ fillH (a.track s)) :=
    fun z hz => hf (hadd z hz)
  refine ⟨(hm.1.comp d1 m1).sub_const _, fun z hz w hw h => ?_,
    fun z hz => Restart.sub_ofReal_mem_H (hm.2.mapsTo (m1 hz)) _, ?_, fun z hz => ?_⟩
  · have h1 : ConformalImage.mapOut (fillH (a.track s)) (f (z + (x : ℂ))) =
        ConformalImage.mapOut (fillH (a.track s)) (f (w + (x : ℂ))) := sub_left_injective h
    exact add_right_cancel (hi (hadd z hz) (hadd w hw) (hm.2.injOn (m1 hz) (m1 hw) h1))
  · exact (hl.1.comp (continuous_id.add continuous_const).continuousOn hadd).add
      (Complex.continuous_im.comp_continuousOn (hL.1.continuousOn.comp d1.continuousOn m1))
  · have h1 : HasDerivAt (fun z : ℂ => f (z + (x : ℂ))) (deriv f (z + (x : ℂ))) z := by
      have h2 : HasDerivAt f (deriv f (z + (x : ℂ))) (z + (x : ℂ)) :=
        (hd.differentiableAt (N1_1.isOpen_H.mem_nhds (hadd z hz))).hasDerivAt
      exact h2.comp_add_const z (x : ℂ)
    have h3 : HasDerivAt (ConformalImage.mapOut (fillH (a.track s)))
        (deriv (ConformalImage.mapOut (fillH (a.track s))) (f (z + (x : ℂ)))) (f (z + (x : ℂ))) :=
      (hm.1.differentiableAt (hD.mem_nhds (m1 hz))).hasDerivAt
    have h4 : deriv T z = deriv (ConformalImage.mapOut (fillH (a.track s))) (f (z + (x : ℂ))) *
        deriv f (z + (x : ℂ)) := ((h3.comp z h1).sub_const _).deriv
    have h5 : ArgOf (Restart.canonDerivLog (fillH (a.track s)) (f (z + (x : ℂ)))).im
        (deriv (ConformalImage.mapOut (fillH (a.track s))) (f (z + (x : ℂ)))) := by
      rw [← hL.2 _ (m1 hz)]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [h4]
    change ArgOf (α (z + (x : ℂ)) +
      (Restart.canonDerivLog (fillH (a.track s)) (f (z + (x : ℂ)))).im) _
    rw [add_comm (α (z + (x : ℂ)))]
    exact N4_1.argOf_mul' h5 (hl.2 _ (hadd z hz))

end IGBlueprint.Lib.N27_4
