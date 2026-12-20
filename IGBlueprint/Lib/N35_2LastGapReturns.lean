import IGBlueprint.Lib.N35_2BrownianReturns
import IGBlueprint.Lib.N35_2GapVariation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint InteractingSLE IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

/-- A label of maximal index, for a nonempty passive list. -/
def lastLabel (a : CircleWord) (h : 0 < a.data.length) : a.Idx :=
  ⟨a.data.length-1,Nat.sub_lt h (by norm_num)⟩

theorem le_lastLabel (a : CircleWord) (h : 0 < a.data.length) (i : a.Idx) : i ≤ lastLabel a h := by
  change i.val ≤ a.data.length-1
  omega

/-- The cumulative finite-variation correction in the last-gap equation
has uniformly bounded increments, independently of the time horizon. -/
theorem last_gap_variation_bound {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) (hl : r.life = ⊤) (hn : 0 < a.data.length) :
    let j := lastLabel a hn
    let E := fun t => -(1/2:ℝ)*(∑ i, a.ρ i*(r.gap a j t-r.gap a i t))
    ∀ s t : ℝ≥0, |E t-E s| ≤ π*(∑ i, |a.ρ i|) := by
  intro j E s t
  have hb (i : a.Idx) (u : ℝ≥0) : r.gap a j u-r.gap a i u ∈ Icc 0 (2*π) := by
    have hm := (ordered_cut_iff a r u).1 (hs.2 u (by simp [hl])).1
    exact ⟨sub_nonneg.2 (hm.1 (le_lastLabel a hn i)),(sub_le_self _ (hm.2 i).1).trans (hm.2 j).2⟩
  have hdiff (i : a.Idx) : |(r.gap a j t-r.gap a i t)-(r.gap a j s-r.gap a i s)| ≤ 2*π := by
    rw [abs_le]
    constructor <;> linarith [(hb i t).1,(hb i t).2,(hb i s).1,(hb i s).2]
  change |-(1/2:ℝ)*(∑ i,a.ρ i*(r.gap a j t-r.gap a i t))-
      (-(1/2:ℝ)*(∑ i,a.ρ i*(r.gap a j s-r.gap a i s)))| ≤ _
  rw [←mul_sub,abs_mul,←Finset.sum_sub_distrib]
  have he (i : a.Idx) : a.ρ i*(r.gap a j t-r.gap a i t)-a.ρ i*(r.gap a j s-r.gap a i s) =
      a.ρ i*((r.gap a j t-r.gap a i t)-(r.gap a j s-r.gap a i s)) := by ring
  simp only [he,abs_neg,abs_div,abs_one,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hsum := Finset.abs_sum_le_sum_abs (fun i : a.Idx => a.ρ i*((r.gap a j t-r.gap a i t)-(r.gap a j s-r.gap a i s))) univ
  simp only [abs_mul] at hsum
  have hsum' : (∑ i, |a.ρ i| *|(r.gap a j t-r.gap a i t)-(r.gap a j s-r.gap a i s)|) ≤ ∑ i, |a.ρ i| *(2*π) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiff i) (abs_nonneg _)
  rw [←Finset.sum_mul] at hsum'
  nlinarith [hsum.trans hsum']

/-- A bounded angular gap with restoring cotangent drift and a uniformly
bounded perturbation must visit the midpoint after every integer time,
provided both signs of the noise have arbitrarily late large increments. -/
theorem midpoint_returns {q c m L : ℝ} (hq : 0 < q) (hc : -2 < c) (hL : 0 ≤ L)
    {S B E : Angle} (hS : Continuous S) (hX : ∀ t, S t ∈ Icc 0 (2*π))
    (hcoll : ∀ t, noCollisionTime S t)
    (hE : ∀ s t, |E t-E s| ≤ L)
    (heq : ∀ t, S t=S 0-Real.sqrt q*B t-m*t+(1+c/2)*cotInt S t+E t-E 0)
    (hplus : ∀ N : ℕ, ∃ n ≥ N, (2*π+|m|+L+1)/Real.sqrt q < B ((n:ℝ≥0)+1)-B n)
    (hminus : ∀ N : ℕ, ∃ n ≥ N, B ((n:ℝ≥0)+1)-B n < -((2*π+|m|+L+1)/Real.sqrt q)) :
    ∀ N : ℕ, ∃ t : ℝ≥0, (N:ℝ≥0) ≤ t ∧ S t=π := by
  have hκ : 0 < 1+c/2 := by linarith
  intro N
  by_contra hno
  push_neg at hno
  have hdiff (n : ℕ) : S ((n:ℝ≥0)+1)-S n =
      -Real.sqrt q*(B ((n:ℝ≥0)+1)-B n)-m+
      (1+c/2)*(∫ u in (n:ℝ)..((n:ℝ)+1), Real.cot (S u.toNNReal/2))+
      (E ((n:ℝ≥0)+1)-E n) := by
    have hi := GapContraction.intervalIntegrable_cot hS (hcoll ((n:ℝ≥0)+1))
    have hj := GapContraction.intervalIntegrable_cot hS (hcoll (n:ℝ≥0))
    have he := intervalIntegral.integral_interval_sub_left hi hj
    change cotInt S ((n:ℝ≥0)+1)-cotInt S n = _ at he
    push_cast at he
    rw [heq ((n:ℝ≥0)+1),heq (n:ℝ≥0)]
    push_cast
    rw [←he]
    ring
  rcases lt_or_gt_of_ne (hno N le_rfl) with hbelow|habove
  · have hsmall (t : ℝ≥0) (ht : (N:ℝ≥0) ≤ t) : S t < π := by
      by_contra hh
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht hS.continuousOn ⟨hbelow.le,le_of_not_gt hh⟩
      exact hno u hu.1 he
    obtain ⟨n,hn,hB⟩ := hminus N
    have hn' : (N:ℝ≥0) ≤ n := by exact_mod_cast hn
    have hInt : 0 ≤ ∫ u in (n:ℝ)..((n:ℝ)+1), Real.cot (S u.toNNReal/2) := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict (by linarith)
      have h := (hcoll ((n:ℝ≥0)+1)).1.filter_mono (ae_mono (Measure.restrict_mono
        (Icc_subset_Icc_left (by positivity : (0:ℝ) ≤ n)) le_rfl))
      filter_upwards [h,ae_restrict_mem measurableSet_Icc] with u hu hum
      have hu0 : 0 ≤ u := (Nat.cast_nonneg n).trans hum.1
      have hnu : (n:ℝ≥0) ≤ u.toNNReal := by
        apply NNReal.coe_le_coe.1
        rw [Real.coe_toNNReal _ hu0,NNReal.coe_natCast]
        exact hum.1
      exact GapTest.cot_half_nonneg hu.1 (hsmall _ (hn'.trans hnu)).le
    have hB' := (div_lt_iff₀ (Real.sqrt_pos.2 hq)).1 (show (2*π+|m|+L+1)/Real.sqrt q < -(B ((n:ℝ≥0)+1)-B n) by linarith)
    have hE' := (abs_le.1 (hE n ((n:ℝ≥0)+1))).1
    have he := hdiff n
    nlinarith [mul_nonneg hκ.le hInt,(hX ((n:ℝ≥0)+1)).2,(hX n).1,le_abs_self m]
  · have hbig (t : ℝ≥0) (ht : (N:ℝ≥0) ≤ t) : π < S t := by
      by_contra hh
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht hS.continuousOn ⟨le_of_not_gt hh,habove.le⟩
      exact hno u hu.1 he
    obtain ⟨n,hn,hB⟩ := hplus N
    have hn' : (N:ℝ≥0) ≤ n := by exact_mod_cast hn
    have hInt : (∫ u in (n:ℝ)..((n:ℝ)+1), Real.cot (S u.toNNReal/2)) ≤ 0 := by
      have hnon : 0 ≤ ∫ u in (n:ℝ)..((n:ℝ)+1), -Real.cot (S u.toNNReal/2) := by
        apply intervalIntegral.integral_nonneg_of_ae_restrict (by linarith)
        have h := (hcoll ((n:ℝ≥0)+1)).1.filter_mono (ae_mono (Measure.restrict_mono
          (Icc_subset_Icc_left (by positivity : (0:ℝ) ≤ n)) le_rfl))
        filter_upwards [h,ae_restrict_mem measurableSet_Icc] with u hu hum
        rw [←GapPath.cot_half_two_pi_sub]
        have hu0 : 0 ≤ u := (Nat.cast_nonneg n).trans hum.1
        have hnu : (n:ℝ≥0) ≤ u.toNNReal := by
          apply NNReal.coe_le_coe.1
          rw [Real.coe_toNNReal _ hu0,NNReal.coe_natCast]
          exact hum.1
        exact GapTest.cot_half_nonneg (M := 2*π-S u.toNNReal) (by linarith [hu.2])
          (by linarith [hbig _ (hn'.trans hnu)])
      rwa [intervalIntegral.integral_neg,neg_nonneg] at hnon
    have hB' := (div_lt_iff₀ (Real.sqrt_pos.2 hq)).1 hB
    have hE' := (abs_le.1 (hE n ((n:ℝ≥0)+1))).2
    have he := hdiff n
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hInt,(hX ((n:ℝ≥0)+1)).1,(hX n).2,neg_abs_le m]

end IGBlueprint.Lib.N35_2
