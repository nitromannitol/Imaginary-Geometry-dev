import IGBlueprint.Lib.N21_1PairCriticalLog
import InteractingSLE.Stochastic.LocalTime.ItoExpectation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

def criticalSpreadEntropyBound (a : CircleWord) : ℝ :=
  (∑ i : a.Idx,|a.ρ i/2|)*((1+Real.log (2*π))*(2*π)+1+2*π)

def criticalRegularEntropyBound (q μ : ℝ) : ℝ :=
  |q*μ| *(2+Real.log (2*π))+4*|q*μ|^2/q

/-- Uniform lower bound for the entropy drift, absorbing one half of
the second-order Itô term. -/
theorem criticalEntropy_drift_lower {q μ : ℝ} (hq : 0 < q)
    {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a)
    (hB : B 0=0) {t : ℝ≥0} (ht : t ≤ T) {j : a.Idx} (hj : ∀ i : a.Idx,i ≤ j)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε≤1) :
    -(∫ r in (0:ℝ)..t, xlogxReg' ε (R.gap a j r.toNNReal)*criticalGapDrift q μ a R j r.toNNReal)≤
      criticalSpreadEntropyBound a+criticalRegularEntropyBound q μ*t+
      q/4*(∫ r in (0:ℝ)..t,xlogxReg'' ε (R.gap a j r.toNNReal)) := by
  let Q (r : ℝ) := R.gap a j r.toNNReal
  let F' (r : ℝ) := xlogxReg' ε (Q r)
  let F'' (r : ℝ) := xlogxReg'' ε (Q r)
  let D (i : a.Idx) (r : ℝ) := cutSpreadRate a R i j r.toNNReal
  let b (r : ℝ) := criticalGapDrift q μ a R j r.toNNReal
  have hQc : Continuous Q := (((hR.2.1 _).add continuous_const).sub hR.1).comp continuous_real_toNNReal
  have hFc : Continuous F' := (continuous_xlogxReg' hε).comp hQc
  have hFcc : Continuous F'' := (continuous_xlogxReg'' hε).comp hQc
  have hbI : IntervalIntegrable b volume 0 t := criticalGapDrift_integrable h hR ht j
  have hdI (i : a.Idx) : IntervalIntegrable (D i) volume 0 t :=
    rawPrefix_spreadRate_integrable h hR ht i j
  have hM : 1≤2*π := by linarith [Real.pi_gt_three]
  have hregularBound (r : ℝ) (hr : r∈Icc 0 (t:ℝ)) :
      |q*μ| *|F' r| ≤q/4*F'' r+criticalRegularEntropyBound q μ := by
    have hrt := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
    have hqrange := ((ordered_cut_iff a R r.toNNReal).1 (h _ hrt).1).2 j
    have hpos : 0 < max (Q r) ε := hε.trans_le (le_max_right _ _)
    have hbound : max (Q r) ε≤2*π := max_le hqrange.2 (hε1.trans hM)
    have hh := mul_abs_one_add_log_le hq (abs_nonneg (q*μ)) hM hpos hbound
    have hh' := mul_le_mul_of_nonneg_left (abs_xlogxReg'_max_le hε hqrange.1) (abs_nonneg (q*μ))
    have he : q/(4*max (Q r) ε)=q/4*F'' r := by
      unfold F'' xlogxReg''
      rw [div_mul_eq_div_div,div_eq_mul_inv]
    rw [he] at hh
    change |q*μ| *|F' r|≤|q*μ| *(|1+Real.log (max (Q r) ε)|+1) at hh'
    rw [mul_add,mul_one] at hh'
    unfold criticalRegularEntropyBound
    linarith
  have hsumI : IntervalIntegrable (fun r : ℝ => ∑ i : a.Idx,|a.ρ i/2| *(|F' r| *D i r)) volume 0 t := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset a.Idx)
      (fun i _ => ((hdI i).continuousOn_mul hFc.abs.continuousOn).const_mul |a.ρ i/2|)
  have hregI : IntervalIntegrable (fun r : ℝ => q/4*F'' r+criticalRegularEntropyBound q μ) volume 0 t :=
    ((hFcc.intervalIntegrable 0 t).const_mul _).add intervalIntegrable_const
  have hdNonneg : ∀ᵐ r ∂volume.restrict (Icc 0 (t:ℝ)), ∀ i : a.Idx, 0≤D i r :=
    ae_all_iff.2 (fun i => rawPrefix_spreadRate_nonneg h ht (hj i))
  have hmono := intervalIntegral.integral_mono_ae_restrict t.2 (hbI.continuousOn_mul hFc.continuousOn).neg
    (hregI.add hsumI) (by
      filter_upwards [hdNonneg,ae_restrict_mem measurableSet_Icc] with r hdr hr
      have hbabs : |b r| ≤|q*μ|+∑ i : a.Idx,|a.ρ i/2| *D i r := by
        unfold b criticalGapDrift
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [neg_mul,abs_neg]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by rw [← show D i r=cutSpreadRate a R i j r.toNNReal from rfl,abs_of_nonneg (hdr i)]) (abs_nonneg _)
      calc
        -(F' r*b r) ≤ |F' r*b r| := neg_le_abs _
        _ = |F' r| *|b r| := abs_mul _ _
        _ ≤ |F' r| *(|q*μ|+∑ i : a.Idx,|a.ρ i/2| *D i r) :=
          mul_le_mul_of_nonneg_left hbabs (abs_nonneg _)
        _ = |q*μ| *|F' r|+∑ i : a.Idx,|a.ρ i/2| *(|F' r| *D i r) := by
          rw [mul_add,Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := add_le_add (hregularBound r hr) le_rfl)
  have he : (∫ r in (0:ℝ)..t, q/4*F'' r+criticalRegularEntropyBound q μ+∑ i : a.Idx,|a.ρ i/2| *(|F' r| *D i r))=
      q/4*(∫ r in (0:ℝ)..t,F'' r)+(t:ℝ)*criticalRegularEntropyBound q μ+
      ∑ i : a.Idx,|a.ρ i/2| *(∫ r in (0:ℝ)..t,|F' r| *D i r) := by
    have hreg : (∫ r in (0:ℝ)..t,q/4*F'' r+criticalRegularEntropyBound q μ)=
        q/4*(∫ r in (0:ℝ)..t,F'' r)+(t:ℝ)*criticalRegularEntropyBound q μ := by
      rw [intervalIntegral.integral_add ((hFcc.intervalIntegrable (μ := volume) 0 t).const_mul (q/4))
        (intervalIntegrable_const (c := criticalRegularEntropyBound q μ))]
      simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have hsumEq : (∫ r in (0:ℝ)..t,∑ i : a.Idx,|a.ρ i/2| *(|F' r| *D i r))=
        ∑ i : a.Idx,|a.ρ i/2| *(∫ r in (0:ℝ)..t,|F' r| *D i r) := by
      rw [intervalIntegral.integral_finset_sum (fun i _ => ((hdI i).continuousOn_mul hFc.abs.continuousOn).const_mul |a.ρ i/2|)]
      simp only [intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_add hregI hsumI).trans (congrArg₂ (·+·) hreg hsumEq)
  have hmono' : -(∫ r in (0:ℝ)..t,F' r*b r)≤
      q/4*(∫ r in (0:ℝ)..t,F'' r)+(t:ℝ)*criticalRegularEntropyBound q μ+
      ∑ i : a.Idx,|a.ρ i/2| *(∫ r in (0:ℝ)..t,|F' r| *D i r) :=
    (intervalIntegral.integral_neg.symm.le.trans hmono).trans_eq he
  have hsum : (∑ i : a.Idx,|a.ρ i/2| *(∫ r in (0:ℝ)..t,|F' r| *D i r))≤criticalSpreadEntropyBound a := by
    unfold criticalSpreadEntropyBound
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (rawPrefix_logSpread_le h hR hB ht (hj i) hε hε1) (abs_nonneg _)
  change -(∫ r in (0:ℝ)..t,F' r*b r)≤criticalSpreadEntropyBound a+
    criticalRegularEntropyBound q μ*t+q/4*(∫ r in (0:ℝ)..t,F'' r)
  linarith

end IGBlueprint.Lib.N21_1Pair
