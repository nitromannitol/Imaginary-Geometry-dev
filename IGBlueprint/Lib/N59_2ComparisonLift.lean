import IGBlueprint.Lib.N59_2CoverChartLift
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2

/-- The literal lift of a comparison chart is obtained by subtracting
its target hydro lift from the source composed lift. -/
theorem comparison_lift {U : Set ℂ} (hU : IsOpen U) (hUH : U⊆H)
    {F f G : ℂ→ℂ} {a b : ℂ→ℝ} (hL : Lift H F a) (hB : Lift H f b)
    (hG : DifferentiableOn ℂ G U) (hm : MapsTo G U H)
    (he : EqOn F (f ∘ G) U) :
    Lift U G (fun z => a z-b (G z)) := by
  refine ⟨(hL.1.mono hUH).sub (hB.1.comp hG.continuousOn hm),?_⟩
  intro z hz
  have hder := ((differentiableAt_of_deriv_ne_zero (hB.2 _ (hm hz)).1).hasDerivAt.comp z
    ((hG z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv
  have hEq : F =ᶠ[𝓝 z] f ∘ G := (hU.eventually_mem hz).mono fun w hw => he hw
  have hq := N5_3LiftDivide.argOf_quotient (hL.2 z (hUH hz)) (hB.2 _ (hm hz))
  rw [hEq.deriv_eq,hder,mul_div_cancel_left₀ _ (hB.2 _ (hm hz)).1] at hq
  exact hq

/-- The comparison lift of the actual two hydro charts, using the fixed
outward cover argument throughout its open comparison domain. -/
theorem cover_hydro_comparison_lift {A B : Curve} {u : ℂ} (hu : u∈H)
    (hA0 : ∃ t : ℝ,A.start=realPt t) (hB0 : ∃ t : ℝ,B.start=realPt t)
    (hA : A.trace⊆closure half\{pole}) (hB : B.trace⊆closure half\{pole})
    {U : Set ℂ} (hU : IsOpen U) (hUH : U⊆H) {G : ℂ→ℂ}
    (hG : DifferentiableOn ℂ G U) (hm : MapsTo G U H)
    (he : EqOn (localCoord (coverOut u ∘ A.hydroChart)) (localCoord B.hydroChart ∘ G) U) :
    Lift U G (fun z => coverArgument (localCoord A.hydroChart z)+A.hydroArg z-B.hydroArg (G z)) :=
  comparison_lift hU hUH (cover_chart_lift_finite hu hA0 hA) (finite_hydroArg_lift hB0 hB) hG hm he

end IGBlueprint.Lib.N59_2
