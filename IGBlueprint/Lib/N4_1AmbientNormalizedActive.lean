import IGBlueprint.Lib.N4_1AmbientNormalizedPk
import IGBlueprint.Lib.N4_1AmbientCompositeGeometry
import IGBlueprint.Lib.N4_1ProtectedChartRegion

/-! The normalized reference stage has exactly the common active
point domain at each closed original-capacity prefix. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt

theorem ambient_pk_neg_iff_active {W : ℝ → ℝ} (hW : Continuous W) {t : ℝ} (ht : 0≤t)
    {z : ℂ} (hz : z∈H) : pk W t z<0 ↔ z∈H\fwdHull W t := by
  constructor
  · intro h
    by_contra hn
    have hle : swallowTime W z≤ENNReal.ofReal t := not_lt.1 (fun hlt => hn (mem_compl_hull hz hlt))
    rw [pk_eq_zero_of_le hle] at h
    exact (lt_irrefl _ h)
  · intro h
    have hlt : ENNReal.ofReal t<swallowTime W z := not_le.1 (fun hle => h.2 ⟨hz,hle⟩)
    rw [pk_eq_of_lt hlt]
    exact im_two_div_neg' (Ito.im_fwdMap_pos hW ht h ⟨ht,le_rfl⟩)

theorem ambient_normalized_active_iff {W V : ℝ → ℝ} (hV : Continuous V)
    {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (p : ProtectedChartGeometry W T a l r K φ) (hφ : IsMapOut K φ)
    (d : ℝ) {t : ℝ≥0} (ht : t≤T)
    (he : EqOn V (fun u => p.U u-d) (Icc 0 (p.s (p.C t))))
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K) :
    z∈H\fwdHull W t ↔ φ (Sec7.targetChange a z)-(d:ℂ)∈H\fwdHull V (p.s (p.C t)) := by
  have hs : 0≤p.s (p.C t) := p.s_nonneg _ (p.clock_mem ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩)
  have hy : φ (Sec7.targetChange a z)∈H :=
    hφ.1.2.mapsTo ⟨Sec7.targetChange_mem_H p.pull.pos hz,hzK⟩
  have hy' : φ (Sec7.targetChange a z)-(d:ℂ)∈H := by
    change 0<(φ (Sec7.targetChange a z)-(d:ℂ)).im
    simpa using (show 0<(φ (Sec7.targetChange a z)).im from hy)
  have hActive : z∈H\fwdHull W t ↔ φ (Sec7.targetChange a z)∈H\fwdHull p.U (p.s (p.C t)) :=
    p.ambient_active_iff hφ ht hz hzK
  rw [hActive]
  change φ (Sec7.targetChange a z)∈H\fwdHull p.U (p.s (p.C t)) ↔ _
  rw [←ambient_pk_neg_iff_active p.Ucont hs hy,←ambient_pk_neg_iff_active hV hs hy',
    ambient_pk_closed_congr hV (p.Ucont.sub continuous_const) hy' hs le_rfl he]
  change pk p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))<0 ↔
    pk (fun u => p.U u-d) (p.s (p.C t)) (φ (Sec7.targetChange a z)-(d:ℂ))<0
  rw [ambient_pk_translate p.U d hy hs]

end IGBlueprint.Lib.N4_1
