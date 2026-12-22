import IGBlueprint.Lib.N25_6TerminalPhaseMatch
import IGBlueprint.Lib.N25_6MappedTerminalLaunch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The common finite-chart field is read exactly in each transported
proper opening. The calibrated phase equality is used at the actual
point of the mapped cap. -/
theorem terminal_mapped_cap_field {U A : Window} (hAU : A≤U)
    {C : Corridor} (hC : C.fits A) {e : PlaneRay} {s k : ℝ} (hk : flowing k)
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} {D N : Nest} {B : Launch}
    (hD : o.usable D) (hB : B.valid D)
    (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s)
    (hN : N.valid) {q f : ℂ→ℂ} {a b α : ℂ→ℝ}
    (hImage : q '' points N.outer.inside=points D.outer.inside)
    (hPoint : ∀ z∈closure (points N.outer.inside),B.embed (pt (q z))=pt (f z))
    (hArg : ∀ z∈points N.outer.inside,B.arg (q z)=b z-a z)
    (hObs : MapsTo f (points N.outer.inside) (points C.obs))
    (hα : C.a=α)
    (hPhys : ∀ z∈points N.outer.inside,
      localCoord (e.inv s) (o.f (q z))=C.f (f z))
    (hPhase : ∀ z∈points N.outer.inside,
      exteriorPhase e s (C.f (f z))-2*Opening.sameBranch D o.f o.a.w (q z)+
        Opening.sameBranch D (deriv o.f) (o.a.w+Real.pi/2) (q z)=α (f z)+b z-a z)
    {x : ExitPair U} (hx : x.1.absolute s=e) {hRef : HField}
    (hCommon : coordField C.obs C.f C.a (chi k) (restrictField A x.2)=restrictField C.obs hRef) :
    (o.fromExit D (Seed.flow k 0 0) s x).2=B.localField D k hRef := by
  have hm : points D.middle.inside⊆points D.outer.inside:=N4_1.middle_subset_outer hD.2.1
  let g:=localCoord B.embed
  have hG (w:ℂ) (hw:w∈points D.outer.inside) :
      ∃ z∈points N.outer.inside,q z=w∧g w=f z∧
        B.arg w=b z-a z:=by
    obtain ⟨z,hz,rfl⟩:=hImage.symm ▸ hw
    exact ⟨z,hz,rfl,congrArg value (hPoint z (subset_closure hz)),hArg z hz⟩
  have hgm : MapsTo g (points D.middle.inside) (points C.obs) := by
    intro w hw
    obtain ⟨z,hz,_,heq,_⟩:=hG w (hm hw)
    rw [heq]
    exact hObs hz
  have hgd : DifferentiableOn ℂ g (points D.middle.inside):=hB.2.2.2.2.2.2.1.mono hm
  have hgi : InjOn g (points D.middle.inside):=by
    intro u hu v hv hEq
    obtain ⟨z,hz,rfl,hzv,_⟩:=hG u (hm hu)
    obtain ⟨w,hw,rfl,hwv,_⟩:=hG v (hm hv)
    have heq : B.embed (pt (q z))=B.embed (pt (q w)):=by
      rw [hPoint _ (subset_closure hz),hPoint _ (subset_closure hw),←hzv,←hwv,hEq]
    exact OnePoint.coe_injective (hB.2.2.2.1
      (subset_closure (mem_image_of_mem pt (hImage ▸ mem_image_of_mem q hz)))
      (subset_closure (mem_image_of_mem pt (hImage ▸ mem_image_of_mem q hw))) heq)
  have hGa : ContinuousOn B.arg (points D.middle.inside):=
    hB.2.2.2.2.2.2.2.1.1.mono hm
  obtain ⟨_,_,hH,_,_,_,hObsC,_,_,_,hFd,hFi,hFm,hLift,_⟩:=hC
  rw [fromExit_field_absolute hx]
  change pullAdd D.middle.inside (localCoord (e.inv s)∘o.f)
    (fun w=>o.windowTerm D k (Seed.flow k 0 0).b w-
      e.chartTerm (Seed.flow k 0 0) s ((localCoord (e.inv s)∘o.f) w)) x.2 =
    coordField D.middle.inside g B.arg (chi k) hRef
  apply terminal_local_field hAU (hObsC.trans hH)
    (hFd.mono hObsC) (hFi.mono hObsC) (hFm.mono_left hObsC)
    (hLift.1.mono hObsC) hgd hgi hgm hGa _ _ hCommon
  · intro w hw
    obtain ⟨z,hz,rfl,hGz,_⟩:=hG w (hm hw)
    simpa [Function.comp_def,hGz] using hPhys z hz
  · intro w hw
    obtain ⟨z,hz,rfl,hGz,hAz⟩:=hG w (hm hw)
    have heq := ordinary_opening_field_term hk he ho hD (hm hw)
    dsimp at heq
    dsimp only [Function.comp_apply]
    rw [heq,hPhys z hz,hPhase z hz,hα,hGz,hAz]
    ring

end IGBlueprint.Lib.N25_6
