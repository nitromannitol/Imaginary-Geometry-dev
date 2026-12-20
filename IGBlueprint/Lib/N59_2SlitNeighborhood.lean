import IGBlueprint.Lib.N59_2JoinedPlanarArc

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N59_2

/-- A straightened terminal arc remains a local half-slit after adjoining
any closed older history that avoids its terminal point. -/
theorem exists_slit_neighborhood {C D : Set ℂ} {p : ℂ}
    (hD : IsClosed D) (hpD : p∉D) (hpH : p∈H)
    (F : ℂ ≃ₜ ℂ) (hp : F 0=p)
    (hC : F '' (Complex.ofReal '' Ioc (-1:ℝ) 0)=C) :
    ∃ r>0,F '' ball 0 r⊆H ∧
      F ⁻¹' (C∪D)∩ball 0 r=(Complex.ofReal '' Iic (0:ℝ))∩ball 0 r := by
  let O := F ⁻¹' (H∩Dᶜ)
  have hO : IsOpen O := (QuantumZipper.isOpen_H.inter hD.isOpen_compl).preimage F.continuous
  have h0 : (0:ℂ)∈O := by change F 0∈H∩Dᶜ; rw [hp]; exact ⟨hpH,hpD⟩
  obtain ⟨δ,hδ,hδO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds h0)
  let r := min δ 1
  have hr : 0<r := lt_min hδ zero_lt_one
  have hsub : ball (0:ℂ) r⊆O := (ball_subset_ball (min_le_left _ _)).trans hδO
  refine ⟨r,hr,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hsub hz).1
  · ext z
    constructor
    · rintro ⟨hz,hzr⟩
      have hzC : F z∈C := hz.resolve_right (hsub hzr).2
      rw [←hC] at hzC
      obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hzC
      have hz' := F.injective he
      exact ⟨⟨x,hx.2,hz'⟩,hzr⟩
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      have hball := ball_subset_ball (min_le_right δ 1) hz
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hball
      refine ⟨Or.inl ?_,hz⟩
      rw [←hC]
      exact ⟨_,⟨x,⟨hball.1,hx⟩,rfl⟩,rfl⟩

end IGBlueprint.Lib.N59_2
