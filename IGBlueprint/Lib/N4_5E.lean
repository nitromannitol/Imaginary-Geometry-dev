import IGBlueprint.Lib.N4_5D
import IGBlueprint.Lib.SphereTopology

set_option autoImplicit false
noncomputable section

open Set Filter Topology

/-! # Moving strip charts by Möbius maps of the sphere (for terminal pockets)

* `stripChart_comp`: a strip chart of a region off `pole`, followed by a homeomorphism of the
  sphere that is holomorphic in the finite chart, is a strip chart of the image region.
* `Θ := (toPole (-i)).symm`, `w ↦ 1/w - i`: it is holomorphic off its pole, so it moves the strip
  charts of bounded Jordan domains (`exists_stripChart`) to charts of domains through `pole`.
-/

namespace IGBlueprint.Lib.N4_5E

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5 IGBlueprint.Lib.SphereTopology

/-- **Transport of a strip chart** by a homeomorphism of the sphere, holomorphic in the finite
chart away from its pole. -/
theorem stripChart_comp (Θ : Sph ≃ₜ Sph)
    (hΘ : ∀ w : ℂ, Θ (pt w) ≠ pole → DifferentiableAt ℂ (value ∘ Θ ∘ pt) w)
    {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) (hU : pole ∉ U) :
    StripChart (Θ ∘ f) (Θ '' U) (Θ x) (Θ y) := by
  obtain ⟨⟨⟨⟨hRh, hRU, hbij, hcont, hdiff⟩, hcl⟩, hx, hy⟩, hinj⟩ := hf
  refine ⟨⟨⟨⟨hRh, ⟨Θ.isOpenMap _ hRU.1, hRU.2.image _ Θ.continuous.continuousOn⟩,
    (Θ.injective.injOn.bijOn_image).comp hbij, Θ.continuous.comp_continuousOn hcont, ?_⟩,
    Θ.continuous.comp_continuousOn hcl⟩, by simp [hx], by simp [hy]⟩,
    Θ.injective.comp_injOn hinj⟩
  intro z hz _
  have hne : ∀ z', pt z' ∈ half → f (pt z') ≠ pole := fun z' hz' he =>
    hU (he ▸ hbij.mapsTo hz')
  have hpw := pt_value' (hne z hz)
  have hd := (hΘ (localCoord f z) (by
    show Θ (pt (value (f (pt z)))) ≠ pole
    rw [hpw]; assumption)).comp z (hdiff z hz (hne z hz))
  refine hd.congr_of_eventuallyEq ?_
  have hzH : z ∈ QuantumZipper.H := mem_H_of_pt hz
  filter_upwards [isOpen_QH.mem_nhds hzH] with z' hz'
  show value (Θ (f (pt z'))) = value (Θ (pt (value (f (pt z')))))
  rw [pt_value' (hne z' (pt_mem_half hz'))]

/-- `w ↦ 1/w - i` on the sphere (`0 ↦ pole`, `pole ↦ -i`). -/
def Θ : Sph ≃ₜ Sph := (toPole (-Complex.I)).symm

theorem Θ_pt {w : ℂ} (hw : w ≠ 0) : Θ (pt w) = pt (w⁻¹ - Complex.I) := by
  rw [Θ, Homeomorph.symm_apply_eq, toPole_apply_pt, sub_neg_eq_add, sub_add_cancel,
    invert_pt_of_ne (inv_ne_zero hw), inv_inv]

theorem Θ_zero : Θ (pt 0) = pole := by
  rw [Θ, Homeomorph.symm_apply_eq]
  rfl

theorem Θ_diff : ∀ w : ℂ, Θ (pt w) ≠ pole → DifferentiableAt ℂ (value ∘ Θ ∘ pt) w := by
  intro w hw
  have hw0 : w ≠ 0 := fun h => hw (h ▸ Θ_zero)
  refine ((differentiableAt_inv hw0).sub_const Complex.I).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw0] with w' hw'
  show value (Θ (pt w')) = w'⁻¹ - Complex.I
  rw [Θ_pt hw']; rfl

/-- **Strip charts of `Θ`-images.** -/
theorem stripChart_Θ {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y)
    (hU : pole ∉ U) : StripChart (Θ ∘ f) (Θ '' U) (Θ x) (Θ y) :=
  stripChart_comp Θ Θ_diff hf hU

end IGBlueprint.Lib.N4_5E
