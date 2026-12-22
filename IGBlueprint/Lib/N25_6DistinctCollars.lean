import IGBlueprint.Lib.N25_6SlitTubeInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA

/-- Two separated analytic collars cannot represent the same disk
boundary coordinate. The inverse disk map would send the same interior
Cayley approach into two disjoint protected neighborhoods. -/
theorem distinct_disk_collars {F J₀ J₁ V₀ V₁ : ℂ→ℂ} {β₀ β₁ : ℂ}
    {r₀ r₁ ε₀ ε₁ : ℝ}
    (hε₀ : 0<ε₀) (hε₁ : 0<ε₁)
    (hV₀ : MapsTo V₀ (ball 0 ε₀∩H) (ball 0 r₀))
    (hV₁ : MapsTo V₁ (ball 0 ε₁∩H) (ball 0 r₁))
    (h₀ : ∀ z∈ball 0 ε₀∩H,J₀ (V₀ z)=F (β₀⁻¹*cayley z))
    (h₁ : ∀ z∈ball 0 ε₁∩H,J₁ (V₁ z)=F (β₁⁻¹*cayley z))
    (hdis : Disjoint (J₀ '' ball 0 r₀) (J₁ '' ball 0 r₁)) :
    β₀≠β₁ := by
  intro he
  let t := min ε₀ ε₁/2
  have ht : 0<t := half_pos (lt_min hε₀ hε₁)
  let z : ℂ := (t:ℂ)*I
  have hzH : z∈H := by
    show 0<((t:ℂ)*I).im
    simpa using ht
  have hzNorm : ‖z‖=t := by simp [z,abs_of_pos ht]
  have hz₀ : z∈ball 0 ε₀∩H := ⟨mem_ball_zero_iff.2 (by
    rw [hzNorm];dsimp [t];linarith [min_le_left ε₀ ε₁]),hzH⟩
  have hz₁ : z∈ball 0 ε₁∩H := ⟨mem_ball_zero_iff.2 (by
    rw [hzNorm];dsimp [t];linarith [min_le_right ε₀ ε₁]),hzH⟩
  have hEq : J₀ (V₀ z)=J₁ (V₁ z) := by rw [h₀ z hz₀,h₁ z hz₁,he]
  exact Set.disjoint_left.1 hdis ⟨V₀ z,hV₀ hz₀,rfl⟩
    ⟨V₁ z,hV₁ hz₁,hEq.symm⟩

end IGBlueprint.Lib.N25_6
