import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N62_4FarStage
import IGBlueprint.Lib.N62_4Sector

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- The actual comparison map of a centered or stopped half-plane is
continuous on the compact portion carried by the original sector image.
Here the physical map is globally continuous on the closed half-plane
but need only be injective along the actual local curve. -/
theorem comparison_compact {F Z : SphereMap} {r : ℝ}
    (hF : ContinuousOn F (pt '' closure (halfDisk r)))
    (hFi : InjOn F (pt '' closure (halfDisk r)))
    (hZ : ContinuousOn Z (closure half)) :
    let K := closure half ∩ Z⁻¹' (F '' (pt '' closure (halfDisk r)))
    IsCompact K ∧ ContinuousOn (InverseOn F (pt '' closure (halfDisk r)) ∘ Z) K := by
  let I := F '' (pt '' closure (halfDisk r))
  let K := closure half ∩ Z⁻¹' I
  have hI : IsCompact I := (compact_base r).image_of_continuousOn hF
  have hK : IsClosed K := hZ.preimage_isClosed_of_isClosed isClosed_closure hI.isClosed
  exact ⟨isClosed_closure.isCompact.of_isClosed_subset hK inter_subset_left,
    (continuousOn_inv hF hFi).comp (hZ.mono inter_subset_left) inter_subset_right⟩

/-- The actual original centered physical path and its comparison
map have the expected directed image, using compact-composition
functoriality on the closed half-plane. -/
theorem centered_comparison_eq {a : Stage} (ha : a.generated)
    {k : ℝ} {w : Word} {x : ℝ} {h : HField}
    (haEq : physicalProbe k w x h=a.path.map (translate x))
    {F : SphereMap} {r : ℝ}
    (hF : ContinuousOn F (pt '' closure (halfDisk r)))
    (hFi : InjOn F (pt '' closure (halfDisk r)))
    (htrace : (physicalProbe k w x h).trace⊆F '' (pt '' closure (halfDisk r))) :
    a.path.map (InverseOn F (pt '' closure (halfDisk r)) ∘ translate x)=
      (physicalProbe k w x h).map (InverseOn F (pt '' closure (halfDisk r))) := by
  let I := F '' (pt '' closure (halfDisk r))
  have hI : IsCompact I := (compact_base r).image_of_continuousOn hF
  have hA := N4_1.trace_path_subset ha
  have hAc : ContinuousOn (translate (x:ℂ)) a.path.trace := (N5_2.continuous_translate (x:ℂ)).continuousOn
  have hmap : MapsTo (translate (x:ℂ)) a.path.trace I := by
    intro z hz
    have h := mem_image_of_mem (translate (x:ℂ)) hz
    rw [←N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hAc,←haEq] at h
    exact htrace h
  rw [haEq,N17_2Chart.map_map (N4_1.isCompact_trace _) hI subset_rfl hAc hmap (continuousOn_inv hF hFi)]

end IGBlueprint.Lib.N62_4
