import IGBlueprint.Lib.N23_1WindowStep
import IGBlueprint.Lib.N74_1Circle

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- A positive-time end of a short actual arc at a strictly separated
force is interior. If it were a circle contact, strict records give a
Jordan frontier and its injective inverse would identify distinct marks. -/
theorem short_window_end_interior {W g : Angle} {t : ℝ≥0} {pole y T : ℝ} {k : ℤ}
    (hW : Continuous W) (ht : 0 < t) (htT : (t : ℝ) < T)
    (hgeom : RadialWindowGeometry W pole y (g 0) T)
    (hread : RadialWindowForceRead W g T)
    (hy : y ∈ Icc (π/2) (3*π/2)) (hpole : pole = W 0+y+2*π*k)
    (hgap : g 0 ∈ Icc (0 : ℝ) (2*π)) (hendgap : g t ∈ Ioo (0 : ℝ) (2*π))
    (hc : ContinuousOn (radialTip W) (Icc 0 t))
    (hcap : ∀ r ≤ t, |(radialCoverTip W r).re-W 0| < π/4)
    (hphys : ∀ r ≤ t, dist (radialTip W r) (cis (W 0)) < 1/2) :
    0 < (radialCoverTip W t).im := by
  let L := radialCoverTip W
  have hgen (r : ℝ≥0) (hr : r ≤ t) : diskGenerated W r := hgeom.1 r ((NNReal.coe_le_coe.2 hr).trans htT.le)
  have hi : InjOn (radialTip W) (Icc 0 t) := hgeom.2.1.mono (fun r hr => (NNReal.coe_le_coe.2 hr.2).trans htT.le)
  have hgeom' : RadialWindowGeometry W pole y (g 0) (t : ℝ) := by
    refine ⟨fun r hr => hgen r (NNReal.coe_le_coe.1 hr),?_,?_,?_⟩
    · exact hgeom.2.1.mono (fun r hr => hr.trans htT.le)
    · exact fun r hr => hgeom.2.2.1 r (hr.trans htT.le)
    · obtain ⟨side,hs,hrec⟩ := hgeom.2.2.2
      exact ⟨side,hs,fun r hr0 hr hrc => hrec r hr0 (hr.trans htT.le) hrc⟩
  obtain ⟨_,side,hrec⟩ := radialCoverTip_contact_order hW hgeom' hy hpole hgap hcap
  by_contra! hn
  have hreal : (L t).im = 0 := le_antisymm hn (radialCoverTip_im_nonneg hW (hgen t le_rfl))
  have htip := radialTip_eq_cis_of_cover_real hW (hgen t le_rfl) hreal
  have htCircle : radialTip W t ∈ circle := by rw [htip]; exact mem_sphere_zero_iff_norm.2 (norm_cis _)
  have hread' := hread t t htT le_rfl htCircle (fun r hr _ => hr)
  rw [if_neg ht.ne'] at hread'
  have hinv : InjOn (radialInv W t) circle := by
    have hsmall := abs_lt.1 (hcap t le_rfl)
    cases side with
    | right =>
      have hrec' := hrec t ht le_rfl hreal
      simp [Side.sign,Side.select] at hrec'
      have ha : W 0 < (L t).re := by linarith [hgap.1,hrec'.1]
      apply radial_right_contact_injOn hW ht hgen hc hi (radialTip_at_zero (hgen 0 zero_le)) htip ha
        (by linarith [hsmall.2,Real.pi_pos]) _ hphys
      intro r hr hrc
      have hh := cover_real_of_radial_circle hW (hgen r hr) hrc
      refine ⟨(L r).re,?_,(radialTip_eq_cis_of_cover_real hW (hgen r hr) hh).symm⟩
      rcases eq_or_lt_of_le (zero_le (a := r)) with h0 | hp
      · change (radialCoverTip W r).re ∈ _
        rw [←h0,radialCoverTip_zero hW (hgen 0 zero_le),Complex.ofReal_re]
        exact ⟨le_rfl,ha.le⟩
      · have hrr := hrec r hp hr hh
        simp [Side.sign,Side.select] at hrr
        refine ⟨by linarith [hrr.1,hgap.1],?_⟩
        rcases eq_or_lt_of_le hr with he | hl
        · rw [he]
        · exact (hrec'.2 r hl hh).le
    | left =>
      have hrec' := hrec t ht le_rfl hreal
      simp [Side.sign,Side.select] at hrec'
      have ha : (L t).re < W 0 := by linarith [hgap.2,hrec'.1]
      apply radialInv_injOn_circle_of_jordan hW (hgen t le_rfl)
      apply (radial_left_contact_frontier hW ht hgen hc hi (radialTip_at_zero (hgen 0 zero_le)) htip ha
        (by linarith [hsmall.1,Real.pi_pos]) _ hphys).1
      intro r hr hrc
      have hh := cover_real_of_radial_circle hW (hgen r hr) hrc
      refine ⟨(L r).re,?_,(radialTip_eq_cis_of_cover_real hW (hgen r hr) hh).symm⟩
      rcases eq_or_lt_of_le (zero_le (a := r)) with h0 | hp
      · change (radialCoverTip W r).re ∈ _
        rw [←h0,radialCoverTip_zero hW (hgen 0 zero_le),Complex.ofReal_re]
        exact ⟨ha.le,le_rfl⟩
      · have hrr := hrec r hp hr hh
        simp [Side.sign,Side.select] at hrr
        refine ⟨?_,by linarith [hrr.1,hgap.2]⟩
        rcases eq_or_lt_of_le hr with he | hl
        · rw [he]
        · linarith [hrec'.2 r hl hh]
  have he : cis (W t+g t) = cis (W t) := hinv (mem_sphere_zero_iff_norm.2 (norm_cis _))
    (mem_sphere_zero_iff_norm.2 (norm_cis _)) hread'
  exact N74_1Full.eq_of_cis_eq (show W t+g t ∈ Ioo (W t) (W t+2*π) from ⟨by linarith [hendgap.1],by linarith [hendgap.2]⟩) he

end IGBlueprint.Lib.N23_1
