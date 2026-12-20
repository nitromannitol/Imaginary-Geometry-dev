import IGBlueprint.Lib.N4_1AmbientInitialAnchor
import IGBlueprint.Lib.N4_1AmbientNormalizedLift
import IGBlueprint.Lib.N4_1CommonTargetChart

/-! The initial common passive chart has a continuous derivative lift
with the actual surviving-real-endpoint normalization. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex SupercriticalConformalCovariance
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ProtectedChartGeometry.ambient_initial_lift (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) :
    ∃ a₀, Lift (H∩(Sec7.targetChange a) ⁻¹' Kᶜ) (φ ∘ Sec7.targetChange a) a₀ ∧
      Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0) := by
  let ψ := Sec7.targetChange a
  let D := H∩ψ ⁻¹' Kᶜ
  have hψ := targetChange_conformal p.pull.pos
  have hDe : D=H∩ψ ⁻¹' (H\K) := by
    ext z
    exact ⟨fun h => ⟨h.1,hψ.2.mapsTo h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hDo : IsOpen D := by
    rw [hDe]
    exact hψ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hK.isOpen
  have hψD : IsConformalBijection ψ D (H\K) := by
    refine ⟨hψ.1.mono inter_subset_left,⟨fun z hz => ⟨hψ.2.mapsTo hz.1,hz.2⟩,hψ.2.injOn.mono inter_subset_left,?_⟩⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hψ.2.surjOn hy.1
    exact ⟨z,⟨hz,hy.2⟩,rfl⟩
  have hF : IsConformalBijection (φ ∘ ψ) D H := isConformalBijection_comp hφ.1 hψD
  obtain ⟨_,hnear,b,hb,hlim⟩ := p.ambient_initial_left_limit hW hW0 hl hr hra hK hφ
  have hnearD : D∈𝓝[H] (l:ℂ) := inter_mem self_mem_nhdsWithin hnear
  exact ambient_normalized_lift hDo hF hb hnearD hlim

end IGBlueprint.Lib.N4_1
