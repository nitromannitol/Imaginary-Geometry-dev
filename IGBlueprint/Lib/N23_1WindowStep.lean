import IGBlueprint.Lib.N23_1CutGeometry
import IGBlueprint.Lib.N23_1LeftRouteData
import IGBlueprint.Lib.N23_1NoContactRouteData
import IGBlueprint.Lib.N23_1CoverForceRead
import IGBlueprint.Lib.N23_1LiftRecords

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- A continuous generated short arc has a last circle contact, including
its launch if there are no positive-time contacts. -/
theorem exists_last_circle_contact {W : Angle} {t : ℝ≥0}
    (hW : Continuous W) (hg : ∀ r ≤ t, diskGenerated W r)
    (hc : ContinuousOn (radialTip W) (Icc 0 t)) :
    ∃ τ ≤ t, radialTip W τ ∈ circle ∧ ∀ r ≤ t, radialTip W r ∈ circle → r ≤ τ := by
  let S := Icc 0 t ∩ radialTip W ⁻¹' circle
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_sphere
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset hS inter_subset_left
  have h0 : 0 ∈ S := by
    refine ⟨⟨le_rfl,zero_le⟩,?_⟩
    change radialTip W 0 ∈ circle
    rw [radialTip_at_zero (hg 0 zero_le)]
    exact mem_sphere_zero_iff_norm.2 (norm_cis _)
  obtain ⟨τ,hτ,hmax⟩ := hSc.exists_isGreatest ⟨0,h0⟩
  exact ⟨τ,hτ.1.2,hτ.2,fun r hr hrc => hmax ⟨⟨zero_le,hr⟩,hrc⟩⟩

/-- A separated restart with a valid chart, small cap and force motion,
and an interior final tip propagates the periodic frontier. -/
theorem PeriodicFrontier.step_of_window {W g : Angle} {s t : ℝ≥0} {pole y T : ℝ} {k : ℤ}
    (h : PeriodicFrontier W g s) (hW : Continuous W)
    (hg : ∀ r ≤ s+t, diskGenerated W r)
    (ht : 0 < t) (htT : (t : ℝ) < T)
    (hgeom : RadialWindowGeometry (RadSew.shiftW W s) pole y (g s) T)
    (hread : RadialWindowForceRead (RadSew.shiftW W s) (RadSew.shiftW g s) T)
    (hy : y ∈ Icc (π/2) (3*π/2)) (hpole : pole = W s+y+2*π*k)
    (hgap : g s ∈ Ioo (0 : ℝ) (2*π)) (hendgap : g (s+t) ∈ Ioo (0 : ℝ) (2*π))
    (hc : ContinuousOn (radialTip (RadSew.shiftW W s)) (Icc 0 t))
    (hL : ContinuousOn (radialCoverTip (RadSew.shiftW W s)) (Icc 0 t))
    (hcap : ∀ r ≤ t, |(radialCoverTip (RadSew.shiftW W s) r).re-W s| < π/4)
    (hphys : ∀ r ≤ t, dist (radialTip (RadSew.shiftW W s) r) (cis (W s)) < 1/2)
    (hEnd : 0 < (radialCoverTip (RadSew.shiftW W s) t).im)
    (hmotion : |W (s+t)+g (s+t)-(W s+g s)| < π/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv (RadSew.shiftW W s) t z-z‖ ≤ ε) :
    PeriodicFrontier W g (s+t) := by
  let U := RadSew.shiftW W s
  let L := radialCoverTip U
  have hUc := RadSew.continuous_shiftW hW s
  have hU0 : U 0 = W s := by simp [U,RadSew.shiftW]
  have hgen (r : ℝ≥0) (hr : r ≤ t) : diskGenerated U r := hgeom.1 r ((NNReal.coe_le_coe.2 hr).trans htT.le)
  have hi : InjOn (radialTip U) (Icc 0 t) := hgeom.2.1.mono (fun r hr => (NNReal.coe_le_coe.2 hr.2).trans htT.le)
  obtain ⟨τ,hτt,hτc,hlast⟩ := exists_last_circle_contact hUc hgen hc
  have hτreal := cover_real_of_radial_circle hUc (hgen τ hτt) hτc
  have hτlt : τ < t := lt_of_le_of_ne hτt (fun he => hEnd.ne' (he ▸ hτreal))
  have htail (r : ℝ≥0) (hr : r ∈ Ioc τ t) : 0 < (L r).im := by
    have hnonneg := radialCoverTip_im_nonneg hUc (hgen r hr.2)
    refine lt_of_le_of_ne hnonneg ?_
    intro he
    have hcircle : radialTip U r ∈ circle := by
      rw [radialTip_eq_cis_of_cover_real hUc (hgen r hr.2) he.symm]
      exact mem_sphere_zero_iff_norm.2 (norm_cis _)
    exact (not_le_of_gt hr.1) (hlast r hr.2 hcircle)
  have hphysread := hread t τ htT hτt hτc hlast
  simp only [RadSew.shiftW,add_zero] at hphysread
  change radialInv U t (cis (W (s+t)+g (s+t))) = (if τ = 0 then cis (W s+g s) else radialTip U τ) at hphysread
  rcases eq_or_lt_of_le (zero_le (a := τ)) with hzero | hpos
  · have htail' : ∀ r ∈ Ioc 0 t, 0 < (L r).im := by simpa [←hzero] using htail
    have hf := radialCoverInv_real_read hUc (hgen t le_rfl) hε hnear
      (by simpa [←hzero] using hphysread) (hmotion.trans (by linarith [Real.pi_pos] : π/2 < π))
    exact h.right_step hW hg hgen ⟨hgap.1.le,hgap.2.le⟩
      (rightStepData_of_no_contact hW hgen ht hc hL hi hcap htail' hε hnear hgap hendgap hf)
  have hphysread' : radialInv U t (cis (W (s+t)+g (s+t))) = cis (L τ).re := by
    rw [if_neg hpos.ne',radialTip_eq_cis_of_cover_real hUc (hgen τ hτt) hτreal] at hphysread
    exact hphysread
  have hgeom' : RadialWindowGeometry U pole y (g s) (t : ℝ) := by
    refine ⟨fun r hr => hgen r (NNReal.coe_le_coe.1 hr),?_,?_,?_⟩
    · exact hgeom.2.1.mono (fun r hr => hr.trans htT.le)
    · exact fun r hr => hgeom.2.2.1 r (hr.trans htT.le)
    · obtain ⟨side,hs,hrec⟩ := hgeom.2.2.2
      exact ⟨side,hs,fun r hr0 hr hrc => hrec r hr0 (hr.trans htT.le) hrc⟩
  obtain ⟨_,side,hrec⟩ := radialCoverTip_contact_order (W := U) (k := k) hUc hgeom' hy
    (by rw [hU0]; exact hpole) ⟨hgap.1.le,hgap.2.le⟩ (by rw [hU0]; exact hcap)
  have hrealτ : L τ = ((L τ).re : ℂ) := Complex.ext (by simp) (by simpa using hτreal)
  have hsmall (r : ℝ≥0) (hr : r ≤ t) := abs_lt.1 (hcap r hr)
  cases side with
  | right =>
    have hrec' (r : ℝ≥0) (hr : r ∈ Ioc 0 t) (hreal : (L r).im = 0) :
        W s+g s < (L r).re ∧ ∀ v < r, (L v).im = 0 → (L v).re < (L r).re := by
      simpa [Side.sign,Side.select,hU0,U,RadSew.shiftW] using hrec r hr.1 hr.2 hreal
    have haccess : RightAccess W g s t := by
      intro r hr hreal
      exact ⟨(hrec' r hr hreal).1,by linarith [(hsmall r hr.2).2,Real.pi_pos]⟩
    have hτright : W s < (L τ).re := by linarith [(hrec' τ ⟨hpos,hτt⟩ hτreal).1,hgap.1]
    have hreal (r : ℝ≥0) (hr : r ≤ τ) (hreal : (L r).im = 0) : (L r).re ∈ Icc (W s) (L τ).re := by
      rcases eq_or_lt_of_le (zero_le (a := r)) with h0 | hp
      · change (radialCoverTip U r).re ∈ _
        rw [←h0,radialCoverTip_zero hUc (hgen 0 zero_le),Complex.ofReal_re]
        change U 0 ∈ _
        rw [hU0]
        exact ⟨le_rfl,hτright.le⟩
      · refine ⟨by linarith [(hrec' r ⟨hp,hr.trans hτt⟩ hreal).1,hgap.1],?_⟩
        rcases eq_or_lt_of_le hr with he | hl
        · rw [he]
        · exact ((hrec' τ ⟨hpos,hτt⟩ hτreal).2 r hl hreal).le
    have hdist : |W (s+t)+g (s+t)-(L τ).re| < π := by
      have ha := abs_lt.1 hmotion
      have hb := (hrec' τ ⟨hpos,hτt⟩ hτreal).1
      have hc := (hsmall τ hτt).2
      exact abs_lt.2 ⟨by linarith [ha.1,hb,hc,hgap.1,Real.pi_pos],by linarith [ha.2,hb,Real.pi_pos]⟩
    have hf := radialCoverInv_real_read hUc (hgen t le_rfl) hε hnear hphysread' hdist
    rw [←hrealτ] at hf
    exact h.right_step hW hg hgen ⟨hgap.1.le,hgap.2.le⟩
      (rightStepData_of_last_contact hW hgen hpos hτlt hc hL hi hτreal hτright hcap hreal htail
        (fun r hr => hphys r (hr.trans hτt)) hε hnear haccess hendgap hf)
  | left =>
    have hrec' (r : ℝ≥0) (hr : r ∈ Ioc 0 t) (hreal : (L r).im = 0) :
        (L r).re < W s+g s-2*π ∧ ∀ v < r, (L v).im = 0 → (L r).re < (L v).re := by
      have hh := hrec r hr.1 hr.2 hreal
      simp [Side.sign,Side.select,hU0,U,RadSew.shiftW,neg_mul,one_mul,neg_lt_neg_iff] at hh
      exact ⟨by linarith [hh.1],fun v hv hrealv => by linarith [hh.2 v hv hrealv]⟩
    have haccess (r : ℝ≥0) (hr : r ∈ Ioc 0 t) (hreal : (L r).im = 0) :
        W s-2*π < (L r).re ∧ (L r).re < W s+g s-2*π :=
      ⟨by linarith [(hsmall r hr.2).1,Real.pi_pos],(hrec' r hr hreal).1⟩
    have hτleft : (L τ).re < W s := by linarith [(hrec' τ ⟨hpos,hτt⟩ hτreal).1,hgap.2]
    have hreal (r : ℝ≥0) (hr : r ≤ τ) (hreal : (L r).im = 0) : (L r).re ∈ Icc (L τ).re (W s) := by
      rcases eq_or_lt_of_le (zero_le (a := r)) with h0 | hp
      · change (radialCoverTip U r).re ∈ _
        rw [←h0,radialCoverTip_zero hUc (hgen 0 zero_le),Complex.ofReal_re]
        change U 0 ∈ _
        rw [hU0]
        exact ⟨hτleft.le,le_rfl⟩
      · refine ⟨?_,by linarith [(hrec' r ⟨hp,hr.trans hτt⟩ hreal).1,hgap.2]⟩
        rcases eq_or_lt_of_le hr with he | hl
        · rw [he]
        · exact ((hrec' τ ⟨hpos,hτt⟩ hτreal).2 r hl hreal).le
    have hdist : |W (s+t)+g (s+t)-2*π-(L τ).re| < π := by
      have ha := abs_lt.1 hmotion
      have hb := (hrec' τ ⟨hpos,hτt⟩ hτreal).1
      have hc := (hsmall τ hτt).1
      exact abs_lt.2 ⟨by linarith [ha.1,hb,Real.pi_pos],by linarith [ha.2,hc,hgap.2,Real.pi_pos]⟩
    have hc' : cis (W (s+t)+g (s+t)-2*π) = cis (W (s+t)+g (s+t)) := by
      simpa using N21_1.cis_sub_int (W (s+t)+g (s+t)) 1
    have hpread : radialInv U t (cis (W (s+t)+g (s+t)-2*π)) = cis (L τ).re := by rw [hc',hphysread']
    have hf := radialCoverInv_real_read hUc (hgen t le_rfl) hε hnear hpread hdist
    rw [←hrealτ] at hf
    exact h.left_step_of_last_contact hW hg hgen hpos hτlt hc hL hi hτreal hτleft hcap hreal htail
      (fun r hr => hphys r (hr.trans hτt)) hε hnear haccess ⟨hgap.1.le,hgap.2.le⟩ hendgap hf

end IGBlueprint.Lib.N23_1
