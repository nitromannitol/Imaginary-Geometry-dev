import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_OpenImage

/-! 9.3/26. Composition of two conformal maps of the half-plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

/-- What an `Extended` map of the half-plane into itself gives in the plane coordinate. -/
theorem local_data {f : SphereMap} {U : Region} (hf : Extended f half U) (hu : U ⊆ half) :
    (∀ z ∈ QuantumZipper.H, f (pt z) = pt (localCoord f z) ∧ localCoord f z ∈ QuantumZipper.H) ∧
    DifferentiableOn ℂ (localCoord f) QuantumZipper.H ∧
    InjOn (localCoord f) QuantumZipper.H := by
  have hmem : ∀ z ∈ QuantumZipper.H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have h1 : ∀ z ∈ QuantumZipper.H,
      f (pt z) = pt (localCoord f z) ∧ localCoord f z ∈ QuantumZipper.H := by
    intro z hz
    obtain ⟨w, hw, hwe⟩ := hu (hf.1.2.2.1.mapsTo (hmem z hz))
    have e : localCoord f z = w := by
      show value (f (pt z)) = w
      rw [← hwe]; rfl
    exact ⟨by rw [e]; exact hwe.symm, e ▸ hw⟩
  refine ⟨h1, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hne : f (pt z) ≠ pole := by rw [(h1 z hz).1]; exact OnePoint.coe_ne_infty _
    exact (hf.1.2.2.2.2 z (hmem z hz) hne).differentiableWithinAt
  · have : f (pt z) = f (pt w) := by rw [(h1 z hz).1, (h1 w hw).1, hzw]
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (hmem z hz) (hmem w hw) this)

theorem ComposeImage {f g : SphereMap} {U V : Region} (hf : Extended f half U) (hu : U ⊆ half)
    (hg : Extended g half V) (hv : V ⊆ half) (hm : MapsTo g (closure half) (closure half)) :
    Extended (f ∘ g) half (f '' V) ∧ f '' V ⊆ half := by
  obtain ⟨hf1, hfd, hfi⟩ := local_data hf hu
  obtain ⟨hg1, hgd, hgi⟩ := local_data hg hv
  have hsub : f '' V ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩; exact hu (hf.1.2.2.1.mapsTo (hv hp))
  have hcont : ContinuousOn (f ∘ g) (closure half) := hf.2.comp hg.2 hm
  have hbij : BijOn f V (f '' V) := (hf.1.2.2.1.injOn.mono hv).bijOn_image
  have hW : IsOpen (pt ⁻¹' V) := hg.1.2.1.1.preimage OnePoint.continuous_coe
  have hWs : pt ⁻¹' V ⊆ QuantumZipper.H := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hv hw
    exact OnePoint.coe_injective hzw ▸ hz
  have hVW : f '' V = pt '' (localCoord f '' (pt ⁻¹' V)) := by
    have hV : V = pt '' (pt ⁻¹' V) :=
      (image_preimage_eq_of_subset (hv.trans (image_subset_range _ _))).symm
    conv_lhs => rw [hV]
    rw [image_image, image_image]
    exact image_congr fun w hw => (hf1 w (hWs hw)).1
  refine ⟨⟨⟨isRegion_half, ⟨?_, hg.1.2.1.2.image _ (hf.1.2.2.2.1.mono hv)⟩,
    hbij.comp hg.1.2.2.1, hcont.mono subset_closure, ?_⟩, hcont⟩, hsub⟩
  · rw [hVW]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_image_H hfd hfi hW hWs)
  · intro z hz _
    have hzH : z ∈ QuantumZipper.H := by
      obtain ⟨w, hw, hwz⟩ := hz
      exact OnePoint.coe_injective hwz ▸ hw
    have hw := (hg1 z hzH).2
    have h2 : DifferentiableAt ℂ (localCoord f ∘ localCoord g) z :=
      (hfd.differentiableAt (isOpen_H'.mem_nhds hw)).comp z
        (hgd.differentiableAt (isOpen_H'.mem_nhds hzH))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_H'.mem_nhds hzH] with t ht
    show value (f (g (pt t))) = value (f (pt (localCoord g t)))
    rw [(hg1 t ht).1]

end IGBlueprint.Lib.N9_3
