import IGBlueprint.Lib.N25_6AimedFinitePath
import IGBlueprint.Lib.N25_6AimedExterior

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE

/-- The sphere inverse specified in Aimed is the actual complex
inverse along every interior physical observation. -/
theorem aimed_inverse_coord {F : SphereMap} {c : Sph} {x : ℝ}
    (hChord : ChordChart F (F '' half) c (realPt x))
    (hUpper : F '' half⊆half)
    {w : ℂ} (hw : pt w∈F '' half) :
    let I := Function.invFunOn (localCoord F) H w
    I∈H ∧ InverseOn F half (pt w)=pt I ∧ localCoord F I=w := by
  intro I
  obtain ⟨v,hv,hvE⟩:=hw
  obtain ⟨u,hu,rfl⟩:=hv
  have hf : localCoord F u=w:=congrArg value hvE
  have hFin (v:ℂ) (hv:v∈H) : F (pt v)≠pole :=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ hUpper ⟨pt v,N1_1.pt_mem_half_iff.2 hv,rfl⟩)
  have hi : InjOn (localCoord F) H := by
    intro a ha b hb he
    apply OnePoint.coe_injective
    apply hChord.1.1.2.2.1.injOn (N1_1.pt_mem_half_iff.2 ha) (N1_1.pt_mem_half_iff.2 hb)
    exact ((N4_5.pt_value' (hFin a ha)).symm.trans (congrArg pt he)).trans (N4_5.pt_value' (hFin b hb))
  have hI : I=u:=by
    show Function.invFunOn (localCoord F) H w=u
    rw [←hf]
    exact hi.leftInvOn_invFunOn hu
  have hS := Classical.epsilon_spec (show ∃ v,v∈half∧F v=pt w from ⟨pt u,N1_1.pt_mem_half_iff.2 hu,hvE⟩)
  have he : InverseOn F half (pt w)=pt u :=
    hChord.1.1.2.2.1.injOn hS.1 (N1_1.pt_mem_half_iff.2 hu) (hS.2.trans hvE.symm)
  exact ⟨hI.symm ▸ hu,by rw [hI];exact he,by rw [hI];exact hf⟩

/-- A continuous inverse launch limit in the spherical statement
is exactly the complex zero limit on the physical tail. -/
theorem aimed_inverse_launch {F : SphereMap} {c : Sph} {x : ℝ}
    (hChord : ChordChart F (F '' half) c (realPt x))
    (hUpper : F '' half⊆half)
    {L : Filter ℝ} {η : ℝ→ℂ}
    (hTail : ∀ᶠ t in L,pt (η t)∈F '' half)
    (hLaunch : Tendsto (fun t=>InverseOn F half (pt (η t))) L (𝓝 (pt 0))) :
    Tendsto (fun t=>Function.invFunOn (localCoord F) H (η t)) L (𝓝 0) := by
  have h := (N4_5.continuousAt_value (OnePoint.coe_ne_infty (0:ℂ))).tendsto.comp hLaunch
  refine h.congr' ?_
  filter_upwards [hTail] with t ht
  change value (InverseOn F half (pt (η t)))=_
  rw [(aimed_inverse_coord hChord hUpper ht).2.1]
  rfl

end IGBlueprint.Lib.N25_6
