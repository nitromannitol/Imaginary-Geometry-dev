import IGBlueprint.Lib.N23_1FinOde

/-! While both gaps stay inside one turn, the distance between a real
boundary access and the force is monotone along the flow. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew

/-- The gap of the force ahead of the driver, with its integrated equation. -/
structure ForceEq (W X : Angle) : Prop where
  cont : Continuous X
  mem : ∀ t, X t ∈ Icc 0 (2*π)
  coll : ∀ t, noCollisionTime X t
  eqn : ∀ t, W t+X t = W 0+X 0+cotInt X t

variable {W : Angle}

theorem continuousOn_backre (hA : AllGen W) (T : ℝ≥0) (y : ℝ) {a b : ℝ} (hbT : b ≤ T) :
    ContinuousOn (fun u : ℝ => (coverStep W u.toNNReal T y).re) (Icc a b) :=
  Complex.continuous_re.comp_continuousOn ((continuousOn_coverStep hA T (z := (y : ℂ)) (by simp)).comp
    continuous_real_toNNReal.continuousOn fun u hu => Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hbT))

theorem continuousOn_backcot (hA : AllGen W) (T : ℝ≥0) (y : ℝ) {a b : ℝ} (hbT : b ≤ T)
    (hin : ∀ u ∈ Icc a b, (coverStep W u.toNNReal T y).re-W u.toNNReal ∈ Ioo 0 (2*π)) :
    ContinuousOn (fun u : ℝ => Real.cot (((coverStep W u.toNNReal T y).re-W u.toNNReal)/2)) (Icc a b) := by
  intro u hu
  have hs : Real.sin (((coverStep W u.toNNReal T y).re-W u.toNNReal)/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hin u hu).1]) (by linarith [(hin u hu).2])).ne'
  have hcot : ContinuousAt Real.cot (((coverStep W u.toNNReal T y).re-W u.toNNReal)/2) := by
    rw [show Real.cot = fun x => Real.cos x/Real.sin x from funext Real.cot_eq_cos_div_sin]
    exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hs
  have hin2 : ContinuousWithinAt (fun u : ℝ => ((coverStep W u.toNNReal T y).re-W u.toNNReal)/2) (Icc a b) u :=
    (((continuousOn_backre hA T y hbT).sub (hA.cont.comp continuous_real_toNNReal).continuousOn).div_const 2) u hu
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun u : ℝ => ((coverStep W u.toNNReal T y).re-W u.toNNReal)/2) (g := Real.cot) hcot hin2

/-- The integrated flow of a real access. -/
theorem back_integral (hA : AllGen W) (T : ℝ≥0) (y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (him : ∀ u ∈ Icc a b, (coverStep W u.toNNReal T y).im = 0)
    (hin : ∀ u ∈ Icc a b, (coverStep W u.toNNReal T y).re-W u.toNNReal ∈ Ioo 0 (2*π)) :
    ∫ u in a..b, Real.cot (((coverStep W u.toNNReal T y).re-W u.toNNReal)/2) =
      (coverStep W b.toNNReal T y).re-(coverStep W a.toNNReal T y).re := by
  let p : ℝ → ℝ := fun u => (coverStep W u.toNNReal T y).re
  let q : ℝ → ℝ := fun u => Real.cot ((p u-W u.toNNReal)/2)
  have hp : ContinuousOn p (Icc a b) := continuousOn_backre hA T y hbT
  have hq : ContinuousOn q (Icc a b) := continuousOn_backcot hA T y hbT hin
  have hmap : MapsTo (fun r : ℝ => a+b-r) (Icc a b) (Icc a b) := fun r hr => ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hsub : Continuous (fun r : ℝ => a+b-r) := continuous_const.sub continuous_id
  have hF := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun r => p (a+b-r))
    (f' := fun r => -q (a+b-r)) hab (hp.comp hsub.continuousOn hmap) (fun r hr => by
      let v := (a+b-r).toNNReal
      have hv0 : 0 < a+b-r := by linarith [hr.2]
      have hvc : (v : ℝ) = a+b-r := Real.coe_toNNReal _ hv0.le
      have hrI := hmap (Ioo_subset_Icc_self hr)
      have h := hin _ hrI
      have hd := hasDerivWithinAt_back hA (T := T) (v := v) (y := y) (Real.toNNReal_pos.2 hv0)
        (NNReal.coe_le_coe.1 (by rw [hvc]; exact hrI.2.trans hbT)) (him _ hrI)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne'
      rw [hvc] at hd
      have h2 : HasDerivWithinAt (fun r : ℝ => a+b-r) (-1) (Ioi r) r :=
        ((hasDerivAt_id r).const_sub (a+b)).hasDerivWithinAt
      refine (hd.comp r h2 (fun x hx => ?_)).congr_deriv ?_
      · have hx' : r < x := hx
        change a+b-x ≤ a+b-r
        linarith
      · change Real.cot ((p (a+b-r)-W (a+b-r).toNNReal)/2)*(-1) = _
        ring)
    ((hq.comp hsub.continuousOn hmap).neg.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left (fun x => q x)] at hF
  simp only [add_sub_cancel_right,add_sub_cancel_left] at hF
  change ∫ u in a..b, q u = p b-p a
  linarith

variable {X : Angle}

theorem ForceEq.integrable (hF : ForceEq W X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal/2)) volume a b := by
  have h (c : ℝ) (hc : 0 ≤ c) := GapContraction.intervalIntegrable_cot hF.cont (hF.coll c.toNNReal)
  have h1 := h a ha
  have h2 := h b hb
  rw [Real.coe_toNNReal _ ha] at h1
  rw [Real.coe_toNNReal _ hb] at h2
  exact h1.symm.trans h2

theorem ForceEq.integral (hF : ForceEq W X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ u in a..b, Real.cot (X u.toNNReal/2) =
      (W b.toNNReal+X b.toNNReal)-(W a.toNNReal+X a.toNNReal) := by
  rw [hF.eqn b.toNNReal,hF.eqn a.toNNReal]
  unfold cotInt
  rw [Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb,
    ←intervalIntegral.integral_interval_sub_left (hF.integrable le_rfl hb) (hF.integrable le_rfl ha)]
  ring

theorem ForceEq.ae_mem (hF : ForceEq W X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ u ∂volume.restrict (Icc a b), X u.toNNReal ∈ Ioo 0 (2*π) := by
  have h := (hF.coll b.toNNReal).1
  rw [Real.coe_toNNReal _ hb] at h
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ha) h

theorem cot_half_le {x y : ℝ} (hx : x ∈ Ioo 0 (2*π)) (hy : y ∈ Ioo 0 (2*π)) (h : x ≤ y) :
    Real.cot (y/2) ≤ Real.cot (x/2) := GapPath.antitoneOn_cot_half' hx hy h

/-- An access beyond the force approaches it along the flow. -/
theorem gap_mono_right (hA : AllGen W) (hF : ForceEq W X) (T : ℝ≥0) (y : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbT : b ≤ T) (him : ∀ u ∈ Icc a b, (coverStep W u.toNNReal T y).im = 0)
    (hin : ∀ u ∈ Icc a b, X u.toNNReal < (coverStep W u.toNNReal T y).re-W u.toNNReal ∧
      (coverStep W u.toNNReal T y).re-W u.toNNReal < 2*π) :
    ((coverStep W b.toNNReal T y).re-W b.toNNReal)-X b.toNNReal ≤
      ((coverStep W a.toNNReal T y).re-W a.toNNReal)-X a.toNNReal := by
  have hin' : ∀ u ∈ Icc a b, (coverStep W u.toNNReal T y).re-W u.toNNReal ∈ Ioo 0 (2*π) :=
    fun u hu => ⟨(hF.mem _).1.trans_lt (hin u hu).1,(hin u hu).2⟩
  have h1 := back_integral hA T y ha hab hbT him hin'
  have h2 := hF.integral ha (ha.trans hab)
  have h3 := intervalIntegral.integral_mono_ae_restrict hab
    ((continuousOn_backcot hA T y hbT hin').intervalIntegrable_of_Icc hab) (hF.integrable ha (ha.trans hab)) (by
      filter_upwards [hF.ae_mem ha (ha.trans hab),ae_restrict_mem measurableSet_Icc] with u hu huI
      exact cot_half_le hu (hin' u huI) (hin u huI).1.le)
  linarith

/-- An access between the driver and the force approaches the force too. -/
theorem gap_mono_left (hA : AllGen W) (hF : ForceEq W X) (T : ℝ≥0) (y : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hbT : b ≤ T) (him : ∀ u ∈ Icc a b, (coverStep W u.toNNReal T y).im = 0)
    (hin : ∀ u ∈ Icc a b, 0 < (coverStep W u.toNNReal T y).re-W u.toNNReal ∧
      (coverStep W u.toNNReal T y).re-W u.toNNReal < X u.toNNReal) :
    X b.toNNReal-((coverStep W b.toNNReal T y).re-W b.toNNReal) ≤
      X a.toNNReal-((coverStep W a.toNNReal T y).re-W a.toNNReal) := by
  have hin' : ∀ u ∈ Icc a b, (coverStep W u.toNNReal T y).re-W u.toNNReal ∈ Ioo 0 (2*π) :=
    fun u hu => ⟨(hin u hu).1,(hin u hu).2.trans_le (hF.mem _).2⟩
  have h1 := back_integral hA T y ha hab hbT him hin'
  have h2 := hF.integral ha (ha.trans hab)
  have h3 := intervalIntegral.integral_mono_ae_restrict hab (hF.integrable ha (ha.trans hab))
    ((continuousOn_backcot hA T y hbT hin').intervalIntegrable_of_Icc hab) (by
      filter_upwards [hF.ae_mem ha (ha.trans hab),ae_restrict_mem measurableSet_Icc] with u hu huI
      exact cot_half_le (hin' u huI) hu (hin u huI).2.le)
  linarith

end IGBlueprint.Lib.N23_1Fin
