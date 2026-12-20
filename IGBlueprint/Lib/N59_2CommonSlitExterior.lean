import IGBlueprint.Lib.N59_2LocalSlitBasis

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- In a common straightened terminal slit neighborhood, one joint
exterior approach selects the same unbounded component for both charts. -/
theorem common_slit_exterior {A B N : Set ℂ} (hA : IsClosed A) (hB : IsClosed B)
    {p : ℂ} (hp : p∈N) (hN : IsOpen N) (P : ℂ→ℂ)
    (hPc : ContinuousOn P N) (hPH : MapsTo P (N∩H) H)
    (hagree : ∀ z∈N,z∈A ↔ P z∈B)
    (F : ℂ ≃ₜ ℂ) (hF : F 0=p) {r : ℝ} (hr : 0<r)
    (hH : F '' ball 0 r⊆H)
    (hflat : F ⁻¹' A∩ball 0 r=(Complex.ofReal '' Iic (0:ℝ))∩ball 0 r)
    (haccess : p∈closure {z∈N | z∈H\fillH A ∧ P z∈H\fillH B}) :
    ∃ V : Set ℂ,IsOpen V ∧ p∈V ∧ V⊆N∩H ∧
      V\A⊆H\fillH A ∧ MapsTo P (V\A) (H\fillH B) := by
  have h0 : (0:ℂ)∈F ⁻¹' N := by change F 0∈N; rwa [hF]
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.1 ((hN.preimage F.continuous).mem_nhds h0)
  let ρ := min δ r
  have hρ : 0<ρ := lt_min hδ hr
  let V := F '' ball 0 ρ
  have hV : IsOpen V := F.isOpenMap _ isOpen_ball
  have hpV : p∈V := ⟨0,mem_ball_self hρ,hF⟩
  have hVN : V⊆N := image_subset_iff.2 ((ball_subset_ball (min_le_left _ _)).trans hδN)
  have hVH : V⊆H := (image_mono (ball_subset_ball (min_le_right _ _))).trans hH
  let C := F '' (ball 0 ρ\(Complex.ofReal '' Iic (0:ℝ)))
  have hC : IsPreconnected C := (slit_tip_preconnected hρ).image F F.continuous.continuousOn
  have hCV : C=V\A := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨⟨w,hw.1,rfl⟩,?_⟩
      intro he
      have hh : w∈F ⁻¹' A∩ball 0 r := ⟨he,ball_subset_ball (min_le_right _ _) hw.1⟩
      rw [hflat] at hh
      exact hw.2 hh.1
    · rintro ⟨⟨w,hw,rfl⟩,hn⟩
      refine ⟨w,⟨hw,?_⟩,rfl⟩
      intro h
      have hh : w∈(Complex.ofReal '' Iic (0:ℝ))∩ball 0 r := ⟨h,ball_subset_ball (min_le_right _ _) hw⟩
      rw [←hflat] at hh
      exact hn hh.1
  obtain ⟨q,hqV,hq⟩ := mem_closure_iff.1 haccess V hV hpV
  have hqC : q∈C := by
    rw [hCV]
    refine ⟨hqV,?_⟩
    intro h
    exact hq.2.1.2 ⟨hq.2.1.1,Or.inl (subset_closure h)⟩
  have hCE : C⊆H\fillH A := connected_subset_exterior hA hC
    (by rw [hCV]; exact fun z hz => ⟨hVH hz.1,hz.2⟩) hqC hq.2.1
  have hCN : C⊆N := by rw [hCV]; exact sdiff_subset.trans hVN
  have hPC : IsPreconnected (P '' C) := hC.image P (hPc.mono hCN)
  have hPB : P '' C⊆H\B := by
    rintro _ ⟨z,hz,rfl⟩
    have hzV : z∈V\A := hCV ▸ hz
    exact ⟨hPH ⟨hCN hz,hVH hzV.1⟩,fun h => hzV.2 ((hagree z (hCN hz)).2 h)⟩
  have hPex : P '' C⊆H\fillH B := connected_subset_exterior hB hPC hPB (mem_image_of_mem _ hqC) hq.2.2
  exact ⟨V,hV,hpV,subset_inter hVN hVH,hCV ▸ hCE,fun z hz => hPex ⟨z,hCV.symm ▸ hz,rfl⟩⟩

end IGBlueprint.Lib.N59_2
