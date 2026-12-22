import IGBlueprint.Lib.N25_6ActualSlitPrefix

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The spherical physical trace union is exactly the image of
the old compact trace and the initial piece of the simple slit. -/
theorem physical_slit_trace {e : PlaneRay} {s t : ℝ} {z : ℂ} {F : SphereMap} {A : Set ℂ}
    (hTrace : e.trace t=e.trace s∪(fun w=>localCoord F w-z) '' A)
    (hAH : A⊆H) (hFin : ∀ w∈H,F (pt w)≠pole) :
    translate z '' (pt '' e.trace t)=translate z '' (pt '' e.trace s)∪F '' (pt '' A) := by
  rw [hTrace,image_union,image_union]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    refine ⟨pt w,⟨w,hw,rfl⟩,?_⟩
    change F (pt w)=pt (localCoord F w-z+z)
    rw [sub_add_cancel]
    exact (N4_5.pt_value' (hFin w (hAH hw))).symm
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    refine ⟨pt (localCoord F w-z),⟨_,⟨w,hw,rfl⟩,rfl⟩,?_⟩
    change pt (localCoord F w-z+z)=F (pt w)
    rw [sub_add_cancel]
    exact N4_5.pt_value' (hFin w (hAH hw))

end IGBlueprint.Lib.N25_6
