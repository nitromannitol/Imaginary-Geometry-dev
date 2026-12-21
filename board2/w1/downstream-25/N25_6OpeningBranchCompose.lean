import IGBlueprint.Lib.N25_6OpeningAbsoluteField
import IGBlueprint.Lib.N25_6CalibratedLaunch

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_3LiftDivide QuantumZipper

/-- The calibrated branch of the short opening and the composition of
the finite chart's calibrated branch with a real-increasing launch
transition agree on the full buffered outer cap. The normalization
is at the true launch access, even if the physical slit is nonsmooth. -/
theorem opening_branch_compose {o : Opening} {N : Nest} (hu : o.usable N)
    {g B : ℂ→ℂ} {δ θ b : ℂ→ℝ}
    (hD : IsPreconnected (points N.outer.inside))
    (h0 : (0:ℂ)∈closure (points N.outer.inside))
    (hB : DifferentiableOn ℂ B (points N.outer.inside))
    (hBm : MapsTo B (points N.outer.inside) H)
    (hg : DifferentiableOn ℂ g H) (hδ : ContinuousOn δ H)
    (hδa : ∀ w∈H,ArgOf (δ w) (g w)) (hθ : Lift H g θ)
    (hb : Lift (points N.outer.inside) B b)
    (hEq : EqOn o.f (g∘B) (points N.outer.inside))
    (hδlim : Tendsto (δ∘B) (𝓝[points N.outer.inside] (0:ℂ)) (𝓝 o.a.w))
    (hθlim : Tendsto (θ∘B) (𝓝[points N.outer.inside] (0:ℂ)) (𝓝 (o.a.w+π/2)))
    (hblim : Tendsto b (𝓝[points N.outer.inside] (0:ℂ)) (𝓝 0)) :
    EqOn (Opening.sameBranch N o.f o.a.w) (δ∘B) (points N.outer.inside)∧
      EqOn (Opening.sameBranch N (deriv o.f) (o.a.w+π/2))
        (fun z=>θ (B z)+b z) (points N.outer.inside) := by
  obtain ⟨⟨hδc,hδ0,hδ'⟩,⟨hθc,hθ0,hθ'⟩⟩:=opening_sameBranch_specs o N hu
  have hδT : Tendsto (Opening.sameBranch N o.f o.a.w)
      (𝓝[points N.outer.inside] (0:ℂ)) (𝓝 o.a.w) := by
    rw [←hδ0]
    exact (hδc 0 h0).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  have hθT : Tendsto (Opening.sameBranch N (deriv o.f) (o.a.w+π/2))
      (𝓝[points N.outer.inside] (0:ℂ)) (𝓝 (o.a.w+π/2)) := by
    rw [←hθ0]
    exact (hθc 0 h0).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  have hCompD : ∀ z∈points N.outer.inside,deriv o.f z=deriv g (B z)*deriv B z := by
    intro z hz
    have hev : o.f=ᶠ[𝓝 z] g∘B:=(N.outer.inside.isOpen.mem_nhds hz).mono hEq
    rw [hev.deriv_eq]
    exact (((hg.differentiableAt (isOpen_H.mem_nhds (hBm hz))).hasDerivAt).comp z
      ((hB.differentiableAt (N.outer.inside.isOpen.mem_nhds hz)).hasDerivAt)).deriv
  refine ⟨arg_lifts_eq_of_boundary_limit hD (hδc.mono subset_closure)
    (hδ.comp hB.continuousOn hBm) (fun z hz=>hδ' z (subset_closure hz))
    (fun z hz=>by rw [hEq hz];exact hδa _ (hBm hz)) h0 hδT hδlim,?_⟩
  apply arg_lifts_eq_of_boundary_limit hD (hθc.mono subset_closure)
    ((hθ.1.comp hB.continuousOn hBm).add hb.1) (fun z hz=>hθ' z (subset_closure hz))
    (fun z hz=>by rw [hCompD z hz];exact N4_5X.argOf_mul (hθ.2 _ (hBm hz)) (hb.2 z hz))
    h0 hθT
  simpa using hθlim.add hblim

end IGBlueprint.Lib.N25_6
