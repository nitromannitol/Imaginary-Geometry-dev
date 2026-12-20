import IGBlueprint.Lib.N4_1AmbientProtectedBound
import IGBlueprint.Lib.N4_1AmbientCompositeGeometry

/-! The actual Loewner images of every active initial point lie in the
upper domain of the moving composite chart. The uniform correction
estimate therefore controls the actual point Poisson factors. -/
set_option autoImplicit false
noncomputable section
open Set Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ProtectedChartGeometry.ambient_point_domain (hW : Continuous W)
    (p : ProtectedChartGeometry W T a l r K φ) (hK : IsHPHull K)
    {t : ℝ≥0} (ht : t≤T) {z : ℂ} (hz : z∈H\fwdHull W t) (hzK : Sec7.targetChange a z∉K) :
    gmap W t z∈H ∩ (mobC a (fun u => W u) p.vk t) ⁻¹' (obstacle p.V K (p.C t))ᶜ := by
  have hc := p.clock_mem ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  obtain ⟨_,hh,hdis,hconj⟩ := p.prefix ht
  have hzV : Sec7.targetChange a z∈H\fwdHull p.V (p.C t) := by
    refine ⟨Sec7.targetChange_mem_H p.pull.pos hz.1,?_⟩
    rw [hh]
    rintro ⟨q,hq,hqe⟩
    exact hz.2 ((Sec7.bijOn_targetChange_H p.pull.pos).injOn (fwdHull_mono.2 t hq) hz.1 hqe ▸ hq)
  refine ⟨?_,?_⟩
  · change 0<(fwdMap W t z+(W t:ℂ)).im
    rw [add_im,ofReal_im,add_zero]
    exact FwdHolo.mapsTo_fwdMap hW t.coe_nonneg hz
  · change mobC a (fun u => W u) p.vk t (gmap W t z)∉obstacle p.V K (p.C t)
    rw [←hconj z hz]
    rintro ⟨q,hq,hqe⟩
    have hqV : q∈H\fwdHull p.V (p.C t) := ⟨hK.1 hq,fun h =>
      Set.disjoint_left.1 hdis (subset_closure hq) (subset_closure h)⟩
    have he := FwdHolo.injOn_fwdMap p.Vcont hc.1 hqV hzV (add_right_cancel hqe)
    exact hzK (he ▸ hq)

theorem ProtectedChartGeometry.ambient_uniform_point_correction (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) :
    ∃ M>0, ∀ t : ℝ≥0, t≤T → ∀ z∈H\fwdHull W t, Sec7.targetChange a z∉K →
      ‖driverCorrection (canonicalChart a K (fun u => W u) t) (W t:ℂ) (gmap W t z)‖≤M := by
  obtain ⟨M,hM,hb⟩ := p.ambient_uniform_correction hW hW0 hl hr hra hK hφ
  refine ⟨M,hM,fun t ht z hz hzK => ?_⟩
  rw [p.canonical_eq hW hK ht]
  exact hb t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩ _ (p.ambient_point_domain hW hK ht hz hzK)

end IGBlueprint.Lib.N4_1
