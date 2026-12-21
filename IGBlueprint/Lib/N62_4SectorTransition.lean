import IGBlueprint.Lib.N62_4ExteriorGerm
import IGBlueprint.Lib.N62_4SectorShrink

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)
open N6_3Nest

/-- Inverting the exchanged first germ yields the actual original
spherical comparison coordinate on the closed exterior collar. -/
theorem exterior_sector_reads {F G : SphereMap} {A B I T : ℂ→ℂ}
    {r a δ : ℝ} (hr : 0<r) (ha : a<r) (hδ : 0<δ)
    (hFi : InjOn F (pt '' closure (halfDisk r)))
    (hGi : InjOn G (pt '' closure (halfDisk r)))
    (hA : EqOn A (localCoord (exchange∘F)) (Hbar∩ball 0 r))
    (hB : EqOn B (localCoord (exchange∘G)) (Hbar∩ball 0 r))
    (hI : MapsTo I (ball 0 δ) (ball 0 a))
    (hIH : MapsTo I (ball 0 δ∩H) H)
    (hIb : MapsTo I (ball 0 δ∩Hbar) Hbar)
    (hInv : EqOn (A∘I) id (ball 0 δ))
    (hT : EqOn T (B∘I) (ball 0 δ))
    (hTi : InjOn T (ball 0 δ)) (hT0 : T 0=0) :
    let R := fun z : ℂ=>I (-z⁻¹)
    let P := fun z : ℂ=>-(T (-z⁻¹))⁻¹
    MapsTo R (exterior δ∩H) (halfDisk r) ∧
    (∀ z∈exterior δ∩Hbar,pt (R z)∈pt '' closure (halfDisk r) ∧
      F (pt (R z))=pt z ∧ G (pt (R z))=pt (P z) ∧
      InverseOn F (pt '' closure (halfDisk r)) (pt z)=pt (R z) ∧
      InverseOn G (pt '' closure (halfDisk r)) (pt (P z))=pt (R z)) := by
  let R := fun z : ℂ=>I (-z⁻¹)
  let P := fun z : ℂ=>-(T (-z⁻¹))⁻¹
  have hRm : MapsTo R (exterior δ∩H) (halfDisk r) :=
    fun z hz=>⟨hIH ⟨hz.1.2,exchange_complex_upper hz.2⟩,ball_subset_ball ha.le (hI hz.1.2)⟩
  refine ⟨hRm,?_⟩
  intro z hz
  have hRbar : R z∈Hbar∩ball 0 r := ⟨hIb ⟨hz.1.2,exchange_complex_closed hz.2⟩,
    ball_subset_ball ha.le (hI hz.1.2)⟩
  have hRbase : pt (R z)∈pt '' closure (halfDisk r) :=
    ⟨R z,cdisk_sub_closure hr ⟨hRbar.1,(mem_ball_zero_iff.mp hRbar.2).le⟩,rfl⟩
  have heA : value (exchange (F (pt (R z))))=-z⁻¹ :=
    (hA hRbar).symm.trans (hInv hz.1.2)
  have heB : value (exchange (G (pt (R z))))=T (-z⁻¹) :=
    (hB hRbar).symm.trans (hT hz.1.2).symm
  have hA0 : -z⁻¹≠0 := neg_ne_zero.mpr (inv_ne_zero hz.1.1)
  have hB0 : T (-z⁻¹)≠0 := fun he=>hA0 (hTi hz.1.2 (mem_ball_self hδ) (he.trans hT0.symm))
  have hAF : exchange (F (pt (R z)))≠pole := fun he=>hA0 (by rw [he] at heA; exact heA.symm)
  have hBG : exchange (G (pt (R z)))≠pole := fun he=>hB0 (by rw [he] at heB; exact heB.symm)
  have hF : F (pt (R z))=pt z := by
    rw [←N3_2.exchange_exchange (F (pt (R z))),←N4_5.pt_value' hAF,heA,
      N17_2Raw.exchange_pt hA0]
    push_cast
    rw [neg_one_mul]
    rw [exchange_complex_twice]
  have hG : G (pt (R z))=pt (P z) := by
    rw [←N3_2.exchange_exchange (G (pt (R z))),←N4_5.pt_value' hBG,heB,N17_2Raw.exchange_pt hB0]
    push_cast
    rw [neg_one_mul]
  refine ⟨hRbase,hF,hG,?_,?_⟩
  · rw [←hF]
    exact inv_left hFi hRbase
  · rw [←hG]
    exact inv_left hGi hRbase

end IGBlueprint.Lib.N62_4
