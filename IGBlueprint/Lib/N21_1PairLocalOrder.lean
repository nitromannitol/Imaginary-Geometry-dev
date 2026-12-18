import IGBlueprint.Lib.N21_1PairGapShift
import IGBlueprint.Lib.N21_1PairCodeKilling
import IGBlueprint.Lib.N21_1PairMarkedLift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Order is preserved by the local integrated force equations, with
any common continuous driver and admissible endpoint occupation.
This applies before the global lifetime and killing are constructed. -/
theorem local_radial_order_from_initial {a : CircleWord} {R : Radial} {T : ℝ≥0}
    (hR : R.frozen a) (ha : Monotone (fun i : a.Idx => R.gap a i 0))
    (hno : ∀ i : a.Idx, ∀ t ≤ T, noCollisionTime (R.gap a i) t)
    (hforce : ∀ i : a.Idx, ∀ t ≤ T, R.V i.val t=R.V i.val 0+cotInt (R.gap a i) t) :
    ∀ t ≤ T, Monotone (fun i : a.Idx => R.gap a i t) := by
  have hc (i : a.Idx) : Continuous (R.gap a i) := ((hR.2.1 _).add continuous_const).sub hR.1
  have hdistance (i j : a.Idx) (s t : ℝ≥0) (hst : s≤t) (ht : t≤T) :
      |R.gap a i t-R.gap a j t| ≤ |R.gap a i s-R.gap a j s| := by
    let d := t-s
    have hd : s+d=t := add_tsub_cancel_of_le hst
    have hsd : s+d≤T := hd.symm ▸ ht
    have hni := noCollisionTime_cut (s := s) (t := d) (hno i _ hsd)
    have hnj := noCollisionTime_cut (s := s) (t := d) (hno j _ hsd)
    have hEq (k : a.Idx) (u : ℝ≥0) (hu : u≤d) :
        R.gap a k (s+u)=R.gap a k s+(R.W s-R.W (s+u))+
          1*cotInt (fun v => R.gap a k (s+v)) u+∫ v in (0:ℝ)..u,(0:ℝ) := by
      have htu : s+u≤T := (add_le_add_right hu s).trans hsd
      have hs : s≤T := hst.trans ht
      have hct := hforce k (s+u) htu
      have hcs := hforce k s hs
      have hi := GapContraction.intervalIntegrable_cot (hc k) (hno k (s+u) htu)
      have hsplit := integral_split_shift (f := fun v => Real.cot (R.gap a k v/2)) (a := s) (s := u) hi
      change cotInt (R.gap a k) (s+u)=cotInt (R.gap a k) s+
        cotInt (fun v => R.gap a k (s+v)) u at hsplit
      rw [hsplit] at hct
      simp only [Radial.gap,one_mul,intervalIntegral.integral_zero,add_zero] at *
      rw [hct,hcs]
      ring
    have hh := forced_gap_comparison (p := 1) (B := fun u => R.W s-R.W (s+u))
      (A₁ := fun _ => 0) (A₂ := fun _ => 0) zero_le_one
      ((hc i).comp (continuous_const.add continuous_id)) ((hc j).comp (continuous_const.add continuous_id))
      continuous_const continuous_const hni hnj (hEq i) (hEq j) d le_rfl
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,hd,sub_self,abs_zero,intervalIntegral.integral_zero,add_zero] using hh
  intro t ht i j hij
  by_contra hbad
  have hb : 0 < R.gap a i t-R.gap a j t := sub_pos.2 (lt_of_not_ge hbad)
  have hstart : R.gap a i 0-R.gap a j 0 ≤ 0 := sub_nonpos.2 (ha hij)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show (0:ℝ≥0)≤t from zero_le)
    (((hc i).sub (hc j)).continuousOn) (show (0:ℝ) ∈ Icc _ _ from ⟨hstart,hb.le⟩)
  have hle := hdistance i j s t hs.2 ht
  change R.gap a i s-R.gap a j s=0 at he
  rw [he,abs_zero] at hle
  rw [abs_of_pos hb] at hle
  exact (not_le_of_gt hb) hle

/-- Specialize order preservation to the prescribed initial word. -/
theorem local_radial_order {a : CircleWord} {R : Radial} {T : ℝ≥0}
    (hR : R.frozen a) (hinit : ∀ i : a.Idx, R.gap a i 0=a.gap i)
    (ha : a.ordered)
    (hno : ∀ i : a.Idx, ∀ t ≤ T, noCollisionTime (R.gap a i) t)
    (hforce : ∀ i : a.Idx, ∀ t ≤ T, R.V i.val t=a.v i+cotInt (R.gap a i) t) :
    ∀ t ≤ T, Monotone (fun i : a.Idx => R.gap a i t) := by
  have hv (i : a.Idx) : R.V i.val 0=a.v i := by simpa [cotInt] using hforce i 0 zero_le
  exact local_radial_order_from_initial hR
    (fun i j hij => by simpa only [hinit] using ha.1 hij) hno
      (fun i t ht => by rw [hv i]; exact hforce i t ht)

/-- A local radial path stays alive whenever all its labels away from
the two initial contact groups are separated from the endpoints and
the two original group weights exceed the continuation threshold. -/
theorem markedLift_not_killed {a : CircleWord} (h₀ : -2 < a.atGap 0) (h₁ : -2 < a.atGap (2*π))
    {V : ℝ≥0 → MarkedPairState a.Idx} {t : ℝ≥0} {ε : ℝ}
    (hε : 0<ε) (hc : 0 ≤ (V t).1 ∧ 0 ≤ (V t).2.1)
    (hb : (V t).1≤1/10 ∧ (V t).2.1≤1/10)
    (hi : ∀ i : a.Idx, ¬(a.gap i=0 ∨ a.gap i=2*π) →
      (V t).2.2.2 i-(V t).2.2.1 ∈ Icc ε (2*π-ε)) :
    ¬ ((radialMarkedLift a V).atCut a t).killed := by
  classical
  let R := radialMarkedLift a V
  have hπ : (1/10:ℝ)<2*π := by linarith [Real.pi_gt_three]
  have ht : (2*π:ℝ) ≠ 0 := by linarith [hπ]
  have he₀ (i : a.Idx) : R.gap a i t=0 ↔ a.gap i=0 ∧ (V t).2.1=0 := by
    rw [show R.gap a i t=_ from radialMarkedLift_gap a V i t]
    by_cases h : a.gap i=0
    · simp [h]
    · by_cases h' : a.gap i=2*π
      · simp only [h,h',ht,if_false,if_true,false_and,iff_false]
        linarith [hb.1,hπ]
      · have hh := (hi i (not_or.2 ⟨h,h'⟩)).1
        simp only [h,h',if_false,false_and,iff_false]
        linarith
  have he₁ (i : a.Idx) : R.gap a i t=2*π ↔ a.gap i=2*π ∧ (V t).1=0 := by
    rw [show R.gap a i t=_ from radialMarkedLift_gap a V i t]
    by_cases h : a.gap i=0
    · simp only [h,ht.symm,if_true,false_and,iff_false]
      linarith [hb.2,hπ]
    · by_cases h' : a.gap i=2*π
      · simp only [h,h',ht,if_false,if_true,true_and,sub_eq_iff_eq_add]
        constructor <;> intro hEq <;> linarith
      · have hh := (hi i (not_or.2 ⟨h,h'⟩)).2
        simp only [h,h',if_false,false_and,iff_false]
        linarith
  have hsum₀ : (R.atCut a t).atGap 0=if (V t).2.1=0 then a.atGap 0 else 0 := by
    rw [cut_atGap_sum]
    simp only [he₀]
    by_cases hz : (V t).2.1=0
    · simp [hz,CircleWord.atGap]
    · simp [hz]
  have hsum₁ : (R.atCut a t).atGap (2*π)=if (V t).1=0 then a.atGap (2*π) else 0 := by
    rw [cut_atGap_sum]
    simp only [he₁]
    by_cases hz : (V t).1=0
    · simp [hz,CircleWord.atGap]
    · simp [hz]
  change ¬(R.atCut a t).killed
  unfold CircleWord.killed
  rw [hsum₀,hsum₁]
  push_neg
  constructor <;> split_ifs <;> linarith

end IGBlueprint.Lib.N21_1Pair
