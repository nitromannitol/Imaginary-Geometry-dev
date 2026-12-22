import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.Basic

/-!
# Reaching a set off a closed line, read through a chart

A chart which is continuous and injective on the compact closure of its source carries
components off a set and their closures to the same objects in the target. So "the component
of the point off `T` has the set `S` in its closure" may be read in the chart.
-/

set_option autoImplicit false

open Set

namespace IGBlueprint.Lib.N34_4

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
variable {φ : X → Y} {U F C S T : Set X}

/-- The closure of an image is the image of the closure. -/
theorem image_closure_of_chart (hK : IsCompact (closure U)) (hc : ContinuousOn φ (closure U))
    (hC : C ⊆ closure U) : φ '' closure C = closure (φ '' C) := by
  have hcl : closure C ⊆ closure U := closure_minimal hC isClosed_closure
  refine Subset.antisymm (hc.mono hcl).image_closure (closure_minimal (image_mono subset_closure) ?_)
  exact ((hK.of_isClosed_subset isClosed_closure hcl).image_of_continuousOn (hc.mono hcl)).isClosed

/-- The image of a component is the component of the image. -/
theorem image_component_of_chart (hK : IsCompact (closure U))
    (hc : ContinuousOn φ (closure U)) (hi : InjOn φ (closure U)) (hF : F ⊆ closure U)
    {x : X} (hx : x ∈ F) :
    φ '' connectedComponentIn F x = connectedComponentIn (φ '' F) (φ x) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hK
  let e : closure U ≃ φ '' closure U := Equiv.Set.imageOfInjOn φ (closure U) hi
  have he : Continuous e :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 hc) _
  let h : closure U ≃ₜ φ '' closure U := he.homeoOfEquivCompactToT2
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image φ
      (hc.mono ((connectedComponentIn_subset _ _).trans hF))).subset_connectedComponentIn
      (mem_image_of_mem φ (mem_connectedComponentIn hx))
      (image_mono (connectedComponentIn_subset _ _))
  · set D := connectedComponentIn (φ '' F) (φ x) with hD
    have hDF : D ⊆ φ '' F := connectedComponentIn_subset _ _
    have hDU : D ⊆ φ '' closure U := hDF.trans (image_mono hF)
    let D' : Set (φ '' closure U) := Subtype.val ⁻¹' D
    have hD' : IsPreconnected D' := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hDU]
      exact isPreconnected_connectedComponentIn
    have hE : IsPreconnected (Subtype.val '' (h.symm '' D')) :=
      (hD'.image _ h.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
    have key : ∀ z : φ '' closure U, φ (h.symm z : X) = (z : Y) := fun z =>
      congrArg Subtype.val (h.apply_symm_apply z)
    have hsub : Subtype.val '' (h.symm '' D') ⊆ F := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨a, ha, hae⟩ := hDF hz
      rw [← hi (hF ha) (h.symm z).2 (hae.trans (key z).symm)]
      exact ha
    have hxD : φ x ∈ D := mem_connectedComponentIn (mem_image_of_mem φ hx)
    have hxm : x ∈ Subtype.val '' (h.symm '' D') := by
      let z : φ '' closure U := ⟨φ x, mem_image_of_mem φ (hF hx)⟩
      refine ⟨h.symm z, mem_image_of_mem _ (show z ∈ D' from hxD), ?_⟩
      exact hi (h.symm z).2 (hF hx) (key z)
    intro y hy
    let z : φ '' closure U := ⟨y, hDU hy⟩
    exact ⟨_, hE.subset_connectedComponentIn hxm hsub
      (mem_image_of_mem _ (mem_image_of_mem _ (show z ∈ D' from hy))), key z⟩

/-- "The component of `ζ` off the line has `S` in its closure" read through the chart. -/
theorem reaches_image (hK : IsCompact (closure U)) (hc : ContinuousOn φ (closure U))
    (hi : InjOn φ (closure U)) (hS : S ⊆ closure U) (T : Set Y) {ζ : X} (hζ : ζ ∈ U \ φ ⁻¹' T) :
    (closure (connectedComponentIn (U \ φ ⁻¹' T) ζ) ∩ (S \ φ ⁻¹' T)).Nonempty ↔
      (closure (connectedComponentIn (φ '' U \ T) (φ ζ)) ∩ (φ '' S \ T)).Nonempty := by
  have hF : U \ φ ⁻¹' T ⊆ closure U := diff_subset.trans subset_closure
  have hC : connectedComponentIn (U \ φ ⁻¹' T) ζ ⊆ closure U :=
    (connectedComponentIn_subset _ _).trans hF
  rw [← image_diff_preimage, ← image_component_of_chart hK hc hi hF hζ,
    ← image_closure_of_chart hK hc hC]
  constructor
  · rintro ⟨x, hx, hxS, hxT⟩
    exact ⟨φ x, mem_image_of_mem φ hx, mem_image_of_mem φ hxS, hxT⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, ⟨s, hs, hsx⟩, hxT⟩
    have : s = x := hi (hS hs) (closure_minimal hC isClosed_closure hx) hsx
    exact ⟨x, hx, this ▸ hs, hxT⟩

end IGBlueprint.Lib.N34_4
