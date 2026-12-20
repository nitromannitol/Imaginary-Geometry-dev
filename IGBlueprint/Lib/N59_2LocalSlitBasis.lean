import IGBlueprint.Lib.N59_2CommonCorridor
import IGBlueprint.Lib.N59_2SlitTip

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A locally straightened terminal slit has a connected exterior
neighborhood basis at its tip, as soon as the tip is accessible from
the unbounded component. -/
theorem local_slit_exterior_basis {A : Set ℂ} (hA : IsClosed A)
    {p : ℂ} (F : ℂ ≃ₜ ℂ) (hp : F 0=p) {r : ℝ} (hr : 0<r)
    (hH : F '' ball 0 r⊆H)
    (hflat : F ⁻¹' A∩ball 0 r=(Complex.ofReal '' Iic (0:ℝ))∩ball 0 r)
    (haccess : p∈closure (H\fillH A)) :
    ∀ N : Set ℂ,IsOpen N → p∈N →
      ∃ M, IsOpen M ∧ p∈M ∧ M⊆N ∧ IsPreconnected ((H\fillH A)∩M) := by
  intro N hN hpN
  have hF0 : (0:ℂ)∈F ⁻¹' N := by change F 0∈N; rwa [hp]
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.1 ((hN.preimage F.continuous).mem_nhds hF0)
  let ρ := min δ r
  have hρ : 0<ρ := lt_min hδ hr
  let M := F '' ball 0 ρ
  have hM : IsOpen M := F.isOpenMap _ isOpen_ball
  have hpM : p∈M := ⟨0,mem_ball_self hρ,hp⟩
  have hMN : M⊆N := image_subset_iff.2 ((ball_subset_ball (min_le_left _ _)).trans hδN)
  let C := F '' (ball 0 ρ\(Complex.ofReal '' Iic (0:ℝ)))
  have hC : IsPreconnected C := (slit_tip_preconnected hρ).image F F.continuous.continuousOn
  have hCM : C⊆M := image_mono sdiff_subset
  have hEq : C=(H\A)∩M := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hwR := ball_subset_ball (min_le_right _ _) hw.1
      refine ⟨⟨hH ⟨w,hwR,rfl⟩,?_⟩,⟨w,hw.1,rfl⟩⟩
      intro h
      have hh : w∈F ⁻¹' A∩ball 0 r := ⟨h,hwR⟩
      rw [hflat] at hh
      exact hw.2 hh.1
    · rintro ⟨hz,⟨w,hw,rfl⟩⟩
      refine ⟨w,⟨hw,?_⟩,rfl⟩
      intro h
      have hh : w∈(Complex.ofReal '' Iic (0:ℝ))∩ball 0 r :=
        ⟨h,ball_subset_ball (min_le_right _ _) hw⟩
      rw [←hflat] at hh
      exact hz.2 hh.1
  have hsub : H\fillH A⊆H\A := by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro h
    exact hz.2 ⟨hz.1,Or.inl (subset_closure h)⟩
  obtain ⟨q,hqM,hqE⟩ := mem_closure_iff.1 haccess M hM hpM
  have hqC : q∈C := by rw [hEq]; exact ⟨hsub hqE,hqM⟩
  have hCE := connected_subset_exterior hA hC (hEq ▸ inter_subset_left) hqC hqE
  have hE : (H\fillH A)∩M=C :=
    subset_antisymm (by rw [hEq]; exact inter_subset_inter_left _ hsub)
      (subset_inter hCE hCM)
  exact ⟨M,hM,hpM,hMN,hE.symm ▸ hC⟩

end IGBlueprint.Lib.N59_2
