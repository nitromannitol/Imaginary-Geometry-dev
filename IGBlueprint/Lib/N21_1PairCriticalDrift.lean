import IGBlueprint.Lib.N21_1PairSpreadRate
import IGBlueprint.Lib.N21_1PairXLogRegular

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

/-- The gap drift at an outermost label after the total critical weight
cancels the singular drift of that label. -/
def criticalGapDrift (q μ : ℝ) (a : CircleWord) (R : Radial) (j : a.Idx) (t : ℝ≥0) : ℝ :=
  -q*μ+∑ i : a.Idx,(a.ρ i/2)*cutSpreadRate a R i j t

theorem criticalGapDrift_integrable {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a)
    {t : ℝ≥0} (ht : t ≤ T) (j : a.Idx) :
    IntervalIntegrable (fun r : ℝ => criticalGapDrift q μ a R j r.toNNReal) volume 0 t := by
  have hi : IntervalIntegrable (fun r : ℝ => ∑ i : a.Idx,(a.ρ i/2)*cutSpreadRate a R i j r.toNNReal) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset a.Idx)
      (fun i _ => (rawPrefix_spreadRate_integrable h hR ht i j).const_mul (a.ρ i/2))
  exact intervalIntegrable_const.add hi

theorem criticalGapDrift_equation {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a)
    (hB : B 0=0) (hρ : a.total = -2) (t : ℝ≥0) (ht : t ≤ T) (j : a.Idx) :
    R.gap a j t=R.gap a j 0-Real.sqrt q*(B t-B 0)+
      ∫ r in (0:ℝ)..t, criticalGapDrift q μ a R j r.toNNReal := by
  have hi (i : a.Idx) := rawPrefix_spreadRate_integrable h hR ht i j
  have hsumI : IntervalIntegrable (fun r : ℝ => ∑ i : a.Idx,(a.ρ i/2)*cutSpreadRate a R i j r.toNNReal) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset a.Idx) (fun i _ => (hi i).const_mul (a.ρ i/2))
  have hEq : (∫ r in (0:ℝ)..t, criticalGapDrift q μ a R j r.toNNReal)=
      -q*μ*t+∑ i : a.Idx,(a.ρ i/2)*(cotInt (R.gap a i) t-cotInt (R.gap a j) t) := by
    unfold criticalGapDrift
    rw [intervalIntegral.integral_add intervalIntegrable_const hsumI,intervalIntegral.integral_finset_sum
      (fun i _ => (hi i).const_mul (a.ρ i/2))]
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul]
    have hh (i : a.Idx) : (∫ r in (0:ℝ)..t,cutSpreadRate a R i j r.toNNReal)=
        cotInt (R.gap a i) t-cotInt (R.gap a j) t := by
      have hj (k : a.Idx) := GapContraction.intervalIntegrable_cot
        (X := R.gap a k) (((hR.2.1 _).add continuous_const).sub hR.1)
        ((h t ht).2.2.1 k).1
      exact intervalIntegral.integral_sub (hj i) (hj j)
    simp only [hh]
    ring
  have hsum : (∑ i : a.Idx,(a.ρ i/2)*(cotInt (R.gap a i) t-cotInt (R.gap a j) t))=
      (∑ i : a.Idx,a.ρ i*cotInt (R.gap a i) t)/2+cotInt (R.gap a j) t := by
    have hw : (∑ i : a.Idx,a.ρ i/2) = -1 := by
      rw [← Finset.sum_div,← CircleWord.total,hρ]
      norm_num
    have hi : (∑ i : a.Idx,a.ρ i/2*cotInt (R.gap a i) t)=
        (∑ i : a.Idx,a.ρ i*cotInt (R.gap a i) t)/2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [show (∑ i : a.Idx,a.ρ i/2*(cotInt (R.gap a i) t-cotInt (R.gap a j) t))=
      (∑ i : a.Idx,a.ρ i/2*cotInt (R.gap a i) t)-(∑ i : a.Idx,a.ρ i/2)*cotInt (R.gap a j) t by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul],hi,hw]
    ring
  have hi₀ := h.initial hB
  have hW₀ : R.W 0=z.1 := congrArg Prod.fst hi₀
  have hV₀ : R.V j.val 0=z.2 j := congrArg (fun p : RawState a => p.2 j) hi₀
  have hf := ((h t ht).2.2.1 j).2
  have hw := (h t ht).2.2.2
  rw [hEq,hsum,hB,sub_zero]
  change R.V j.val t+a.offset j-R.W t=R.V j.val 0+a.offset j-R.W 0-Real.sqrt q*B t+
    (-q*μ*t+((∑ i : a.Idx,a.ρ i*cotInt (R.gap a i) t)/2+cotInt (R.gap a j) t))
  rw [hW₀,hV₀,hf,hw]
  ring

theorem rawPrefix_spreadRate_integral_le {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a) (hB : B 0=0)
    {t : ℝ≥0} (ht : t ≤ T) {i j : a.Idx} (hij : i ≤ j) :
    (∫ r in (0:ℝ)..t, cutSpreadRate a R i j r.toNNReal) ≤ 2*π := by
  rw [rawPrefix_spreadRate_primitive h hR hB t ht]
  have ha := (ordered_cut_iff a R 0).1 (h 0 bot_le).1
  have hb := (ordered_cut_iff a R t).1 (h t ht).1
  have hpos := hb.1 hij
  have hupper := (ha.2 j).2
  have hlower := (ha.2 i).1
  unfold liftedForce Radial.gap at *
  linarith

/-- The absolute drift of an outermost critical gap has a uniform
total-variation bound on a finite live prefix. -/
theorem criticalGapDrift_abs_le {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a)
    (hB : B 0=0) {t : ℝ≥0} (ht : t ≤ T) {j : a.Idx} (hj : ∀ i : a.Idx,i ≤ j) :
    (∫ r in (0:ℝ)..t, |criticalGapDrift q μ a R j r.toNNReal|)≤
      |q*μ| *t+∑ i : a.Idx,|a.ρ i/2| *(2*π) := by
  have hI := criticalGapDrift_integrable h hR ht j
  have hi (i : a.Idx) := rawPrefix_spreadRate_integrable h hR ht i j
  have hsumI : IntervalIntegrable (fun r : ℝ => ∑ i : a.Idx,|a.ρ i/2| *cutSpreadRate a R i j r.toNNReal) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset a.Idx) (fun i _ => (hi i).const_mul |a.ρ i/2|)
  have hae : ∀ᵐ r ∂volume.restrict (Icc 0 (t:ℝ)),
      ∀ i : a.Idx, 0≤cutSpreadRate a R i j r.toNNReal :=
    ae_all_iff.2 (fun i => rawPrefix_spreadRate_nonneg h ht (hj i))
  have hmono := intervalIntegral.integral_mono_ae_restrict t.2 hI.abs
    ((intervalIntegrable_const (c := |q*μ|)).add hsumI) (by
      filter_upwards [hae] with r hr
      unfold criticalGapDrift
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [neg_mul,abs_neg]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hr i)])
  have he : (∫ r in (0:ℝ)..t, |q*μ|+∑ i : a.Idx,|a.ρ i/2| *cutSpreadRate a R i j r.toNNReal)=
      (∫ r in (0:ℝ)..t, (|q*μ|:ℝ))+
        ∫ r in (0:ℝ)..t, ∑ i : a.Idx,|a.ρ i/2| *cutSpreadRate a R i j r.toNNReal :=
    intervalIntegral.integral_add intervalIntegrable_const hsumI
  have hsum : (∫ r in (0:ℝ)..t, ∑ i : a.Idx,|a.ρ i/2| *cutSpreadRate a R i j r.toNNReal)=
      ∑ i : a.Idx, ∫ r in (0:ℝ)..t, |a.ρ i/2| *cutSpreadRate a R i j r.toNNReal :=
    intervalIntegral.integral_finset_sum (fun i _ => (hi i).const_mul |a.ρ i/2|)
  change (∫ r in (0:ℝ)..t, |criticalGapDrift q μ a R j r.toNNReal|)≤
    ∫ r in (0:ℝ)..t, |q*μ|+∑ i : a.Idx,|a.ρ i/2| *cutSpreadRate a R i j r.toNNReal at hmono
  rw [he,hsum] at hmono
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul] at hmono
  refine hmono.trans ?_
  rw [mul_comm (t:ℝ)]
  refine add_le_add le_rfl ?_
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (rawPrefix_spreadRate_integral_le h hR hB ht (hj i)) (abs_nonneg _)

end IGBlueprint.Lib.N21_1Pair
