import IGBlueprint.Lib.N59_2HydroLift
import IGBlueprint.Lib.N59_2CoverActual

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2

/-- The finite-history inverse hydro lift and the outward cover lift
compose with their literal real arguments. -/
theorem cover_chart_lift_finite {A : Curve} {u : ℂ} (hu : u∈H)
    (h0 : ∃ x : ℝ,A.start=realPt x) (hA : A.trace⊆closure half\{pole}) :
    Lift H (localCoord (coverOut u ∘ A.hydroChart))
      (fun z => coverArgument (localCoord A.hydroChart z)+A.hydroArg z) := by
  let f := localCoord A.hydroChart
  let g := localCoord (coverOut u)
  have hf := finite_halfCut_hydro h0 hA
  have hfc := Hydro.isConformalBijection_localCoord hf.1.1
  have hfa := finite_hydroArg_lift h0 hA
  have hga := cover_out_lift hu
  have hm (z : ℂ) (hz : z∈H) : f z∈H := (hfc.2.mapsTo hz).1
  have hgd : DifferentiableOn ℂ g H := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hga.2 z hz).1).differentiableWithinAt
  have he (z : ℂ) (hz : z∈H) : localCoord (coverOut u ∘ A.hydroChart) z=(g ∘ f) z := by
    obtain ⟨w,hw,heq⟩ := hf.1.1.2.2.1.mapsTo (show pt z∈half from ⟨z,hz,rfl⟩)
    change value (coverOut u (A.hydroChart (pt z)))=g (localCoord A.hydroChart z)
    rw [Hydro.localCoord_pt heq.symm,←heq]
    rfl
  refine ⟨(hga.1.comp hfc.1.continuousOn hm).add hfa.1,fun z hz => ?_⟩
  have hEq : localCoord (coverOut u ∘ A.hydroChart) =ᶠ[𝓝 z] g ∘ f :=
    (QuantumZipper.isOpen_H.eventually_mem hz).mono (fun w hw => he w hw)
  have hd := ((hgd _ (hm z hz)).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hm z hz))).hasDerivAt.comp z
    ((hfc.1 z hz).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  rw [hEq.deriv_eq,hd.deriv]
  exact N4_5X.argOf_mul (hga.2 _ (hm z hz)) (hfa.2 z hz)

end IGBlueprint.Lib.N59_2
