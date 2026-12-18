import IGBlueprint.Lib.N21_1PairCriticalDrift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

/-- The entropy derivative times a cotangent spread has a uniform
integral bound at an outermost radial force. -/
theorem rawPrefix_logSpread_le {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a)
    (hB : B 0=0) {t : ℝ≥0} (ht : t ≤ T) {i j : a.Idx} (hij : i ≤ j)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε≤1) :
    (∫ r in (0:ℝ)..t, |xlogxReg' ε (R.gap a j r.toNNReal)| *cutSpreadRate a R i j r.toNNReal)≤
      (1+Real.log (2*π))*(2*π)+1+2*π := by
  let D (r : ℝ) := liftedForce a R j r.toNNReal-liftedForce a R i r.toNNReal
  let Q (r : ℝ) := max (R.gap a j r.toNNReal) ε
  let d (r : ℝ) := cutSpreadRate a R i j r.toNNReal
  have hM : 1≤2*π := by linarith [Real.pi_gt_three]
  have hDc : Continuous D := by
    unfold D liftedForce
    exact (((hR.2.1 j.val).comp continuous_real_toNNReal).add continuous_const).sub
      (((hR.2.1 i.val).comp continuous_real_toNNReal).add continuous_const)
  have hgap : Continuous (R.gap a j) := ((hR.2.1 _).add continuous_const).sub hR.1
  have hQc : Continuous Q := (hgap.comp continuous_real_toNNReal).max continuous_const
  have hdI : IntervalIntegrable d volume 0 t := rawPrefix_spreadRate_integrable h hR ht i j
  have hd : ∀ᵐ r ∂volume.restrict (Icc 0 (t:ℝ)), 0≤d r := rawPrefix_spreadRate_nonneg h ht hij
  have hD (r : ℝ) (hr : r∈Icc 0 (t:ℝ)) : D r=D 0-∫ v in (0:ℝ)..r,d v := by
    have hr' : r.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hh := rawPrefix_spreadRate_primitive h hR hB r.toNNReal (hr'.trans ht) i j
    rw [Real.coe_toNNReal _ hr.1] at hh
    have hEq : (∫ v in (0:ℝ)..r,d v)=D 0-D r := by
      simpa only [d,D,Real.toNNReal_zero] using hh
    linarith
  have hDQ (r : ℝ) (hr : r∈Icc 0 (t:ℝ)) : 0≤D r ∧ D r≤Q r := by
    have hrt := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
    have ho := (ordered_cut_iff a R r.toNNReal).1 (h _ hrt).1
    have hlow := (ho.2 i).1
    have hji := ho.1 hij
    unfold D Q liftedForce Radial.gap at *
    exact ⟨by linarith,(show R.V j.val r.toNNReal+a.offset j-(R.V i.val r.toNNReal+a.offset i)≤
      R.V j.val r.toNNReal+a.offset j-R.W r.toNNReal from by linarith).trans (le_max_left _ _)⟩
  have hQ (r : ℝ) (hr : r∈Icc 0 (t:ℝ)) : ε≤Q r ∧ Q r≤2*π := by
    have hrt := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
    exact ⟨le_max_right _ _,max_le (((ordered_cut_iff a R r.toNNReal).1 (h _ hrt).1).2 j).2 (hε1.trans hM)⟩
  have hlog := integral_log_spread_le (show (0:ℝ)≤t from t.2) hε hε1 hM hDc.continuousOn
    hQc.continuousOn hdI hD hDQ hQ hd
  have hI₁ : IntervalIntegrable (fun r : ℝ => |xlogxReg' ε (R.gap a j r.toNNReal)| *d r) volume 0 t :=
    hdI.continuousOn_mul (((continuous_xlogxReg' hε).comp (hgap.comp continuous_real_toNNReal)).abs.continuousOn)
  have hI₂ : IntervalIntegrable (fun r => |1+Real.log (Q r)| *d r) volume 0 t :=
    hdI.continuousOn_mul ((continuousOn_const.add (hQc.continuousOn.log (fun r _ =>
      (hε.trans_le (le_max_right (R.gap a j r.toNNReal) ε)).ne'))).abs)
  have hmono := intervalIntegral.integral_mono_ae_restrict t.2 hI₁ (hI₂.add hdI) (by
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with r hr hmem
    have hrt := (Real.toNNReal_le_iff_le_coe.2 hmem.2).trans ht
    have hnon := (((ordered_cut_iff a R r.toNNReal).1 (h _ hrt).1).2 j).1
    have hh := mul_le_mul_of_nonneg_right (abs_xlogxReg'_max_le hε hnon) hr
    change |xlogxReg' ε (R.gap a j r.toNNReal)| *d r ≤ _ at hh
    calc
      _ ≤ (|1+Real.log (Q r)|+1)*d r := hh
      _ = _ := by ring)
  have he : (∫ r in (0:ℝ)..t,|1+Real.log (Q r)| *d r+d r)=
      (∫ r in (0:ℝ)..t,|1+Real.log (Q r)| *d r)+∫ r in (0:ℝ)..t,d r :=
    intervalIntegral.integral_add hI₂ hdI
  have hmono' : (∫ r in (0:ℝ)..t,|xlogxReg' ε (R.gap a j r.toNNReal)| *d r)≤
      (∫ r in (0:ℝ)..t,|1+Real.log (Q r)| *d r)+∫ r in (0:ℝ)..t,d r :=
    hmono.trans_eq he
  clear hmono
  have hdBound := rawPrefix_spreadRate_integral_le h hR hB ht hij
  have hD0 : D 0≤2*π := by
    have ho := (ordered_cut_iff a R 0).1 (h 0 bot_le).1
    have hi := (ho.2 i).1
    have hj := (ho.2 j).2
    unfold D liftedForce Radial.gap at *
    simp only [Real.toNNReal_zero]
    linarith
  have hcoeff : 0≤1+Real.log (2*π) := by linarith [Real.log_nonneg hM]
  have hb := mul_le_mul_of_nonneg_left hD0 hcoeff
  change (∫ r in (0:ℝ)..t,d r)≤2*π at hdBound
  linarith

end IGBlueprint.Lib.N21_1Pair
