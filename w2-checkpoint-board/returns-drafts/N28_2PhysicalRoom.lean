import IGBlueprint.Lib.N28_2CommonObservedPrefix
import IGBlueprint.Lib.N28_2ReceivingSlit

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_6LaunchGeometry N4_6PhysicalClosed N4_6RegularBase

/-- The physical inverse of an actual receiving component is defined
on the whole upper half-plane and has closed values on its regular
base. A compact common launch contained in this set inherits the
exact closed physical map without extending the physical inverse
across a slit. -/
theorem physical_room_map {C : Cap} {N : Nest} (hN : N.valid)
    {l r : ℝ} {P : ℂ→ℂ}
    (hPc : ContinuousOn P QuantumZipper.H)
    (hPm : MapsTo P QuantumZipper.H (points C.inside))
    (hext : ∀ x∈Ioo l r,PhysicalAt P x)
    {J : SphereMap} (hJc : ContinuousOn J (closure (onSphere N.outer.inside)))
    (hJm : MapsTo J (closure (onSphere N.outer.inside))
      (pt '' (QuantumZipper.H ∪ Complex.ofReal '' Ioo l r))) :
    let R := fun z=>pt (closedValue P (value (J z)))
    ContinuousOn R (closure (onSphere N.outer.inside)) ∧
    MapsTo R (closure (onSphere N.outer.inside)) (closure (onSphere C.inside)) := by
  intro R
  let V := QuantumZipper.H ∪ Complex.ofReal '' Ioo l r
  have hV : MapsTo value (pt '' V) V := by rintro _ ⟨z,hz,rfl⟩; exact hz
  have hcV : ContinuousOn value (pt '' V) :=
    fun z hz=>(N4_5.continuousAt_value (by obtain ⟨w,hw,rfl⟩ := hz; exact OnePoint.coe_ne_infty w)).continuousWithinAt
  have hP := continuousOn_physical_closed hPc hext
  refine ⟨OnePoint.continuous_coe.continuousOn.comp
    (hP.comp (hcV.comp hJc hJm) (hV.comp hJm)) (mapsTo_univ _ _),?_⟩
  intro z hz
  obtain ⟨y,hy,hyJ⟩ := hJm hz
  change pt (closedValue P (value (J z)))∈closure (onSphere C.inside)
  rw [←hyJ,show value (pt y)=y from rfl]
  rcases hy with hy|⟨x,hx,rfl⟩
  · rw [closedValue,if_pos hy]
    exact subset_closure (mem_image_of_mem pt (hPm hy))
  · obtain ⟨δ,hδ,G,hGc,hGe⟩ := hext x hx
    have hev : ∀ᶠ u in 𝓝[QuantumZipper.H] (x:ℂ),u∈ball (x:ℂ) δ∩QuantumZipper.Hbar := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hδ),self_mem_nhdsWithin] with u hu huH
      exact ⟨hu,QuantumZipper.H_subset_Hbar huH⟩
    have hlim : Tendsto P (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 (G x)) := by
      refine ((hGc _ ⟨mem_ball_self hδ,by simp [QuantumZipper.Hbar]⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hev))).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hδ),self_mem_nhdsWithin] with u hu huH
      exact hGe ⟨hu,huH⟩
    have hpt := OnePoint.continuous_coe.continuousAt.tendsto.comp hlim
    haveI := N4_5X.nhdsWithin_QH_neBot x
    rw [closedValue_eq_half_extension hGc hGe ⟨mem_ball_self hδ,by simp [QuantumZipper.Hbar]⟩]
    exact isClosed_closure.mem_of_tendsto hpt (self_mem_nhdsWithin.mono fun u hu=>
      subset_closure (mem_image_of_mem pt (hPm hu)))

end IGBlueprint.Lib.N28_2
