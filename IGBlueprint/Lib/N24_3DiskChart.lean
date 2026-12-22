import IGBlueprint.S22Data
import IGBlueprint.Lib.Hydro
import SupercriticalConformalCovariance.ZBConformal.Covariance

/-! The disk uniformization in finite coordinates, kept apart from the 24.3 charts so that 33.2 can use it. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint InteractingSLE SupercriticalConformalCovariance

/-- A sphere uniformization of the disk onto a finite window gives an
actual complex conformal bijection of their open finite coordinate sets. -/
theorem disk_uniformization_local {U : Window} {f : SphereMap}
    (hf : IsUniformization f disc (onSphere U)) :
    IsConformalBijection (localCoord f) D (points U) := by
  obtain ⟨_,_,hbij,_,hdiff⟩ := hf
  have hval : ∀ z∈D,∃ w∈points U,f (pt z)=pt w := fun z hz=>by
    obtain ⟨w,hw,he⟩ := hbij.mapsTo (show pt z∈disc from ⟨z,hz,rfl⟩)
    exact ⟨w,hw,he.symm⟩
  refine ⟨fun z hz=>?_,⟨fun z hz=>?_,fun z₁ h₁ z₂ h₂ h=>?_,fun w hw=>?_⟩⟩
  · obtain ⟨w,_,hw⟩ := hval z hz
    refine (hdiff z ⟨z,hz,rfl⟩ ?_).differentiableWithinAt
    rw [hw]
    exact OnePoint.coe_ne_infty w
  · obtain ⟨w,hw,he⟩ := hval z hz
    rw [Hydro.localCoord_pt he]
    exact hw
  · obtain ⟨w₁,_,hw₁⟩ := hval z₁ h₁
    obtain ⟨w₂,_,hw₂⟩ := hval z₂ h₂
    rw [Hydro.localCoord_pt hw₁,Hydro.localCoord_pt hw₂] at h
    exact OnePoint.coe_injective (hbij.injOn ⟨z₁,h₁,rfl⟩ ⟨z₂,h₂,rfl⟩ (by change f (pt z₁)=f (pt z₂);rw [hw₁,hw₂,h]))
  · obtain ⟨x,⟨z,hz,rfl⟩,hx⟩ := hbij.surjOn (show pt w∈onSphere U from ⟨w,hw,rfl⟩)
    exact ⟨z,hz,Hydro.localCoord_pt hx⟩

end IGBlueprint.Lib.N24_3
