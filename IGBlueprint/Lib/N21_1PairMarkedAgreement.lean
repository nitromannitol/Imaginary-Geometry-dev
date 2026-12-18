import IGBlueprint.Lib.N21_1PairMarkedWindowConvert
import IGBlueprint.Lib.N21_1PairMarkedShift
import IGBlueprint.Lib.N21_1PairMarkedReflect
import IGBlueprint.Lib.N21_1PairAgreement

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A common marked state with a positive second gap has a forward
interval of equality by the uniform one-sided vector comparison. -/
theorem marked_local_agreement_left {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q) (hr : -2 < r)
    {rem : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 rem) (hRb : ∀ x, |rem x| ≤ 5)
    {B : Angle} {V V' : ℝ≥0 → MarkedPairState ι} {T a : ℝ≥0} (ha : a < T)
    (h : MarkedPairPath q μ l r rem dr B V T) (h' : MarkedPairPath q μ l r rem dr B V' T)
    (hV : Continuous V) (hV' : Continuous V') (he : V a=V' a) (hy : 0 < (V a).2.1) :
    ∃ b, a < b ∧ b ≤ T ∧ ∀ t ∈ Icc a b, V t=V' t := by
  let ε := (V a).2.1/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let S := {t : ℝ≥0 | ε < (V t).2.1 ∧ ε < (V' t).2.1}
  have hS : IsOpen S := (isOpen_lt continuous_const hV.snd.fst).inter (isOpen_lt continuous_const hV'.snd.fst)
  have haS : a ∈ S := by
    change ε < (V a).2.1 ∧ ε < (V' a).2.1
    rw [← he]
    dsimp [ε]
    constructor <;> linarith
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 hS a haS
  let b := min T (a+(δ/2).toNNReal)
  have hab : a < b := lt_min ha (lt_add_of_pos_right _ (Real.toNNReal_pos.2 (by positivity)))
  have hbT : b ≤ T := min_le_left _ _
  have hwindow (t : ℝ≥0) (ht : t ∈ Icc a b) : ε ≤ (V t).2.1 ∧ ε ≤ (V' t).2.1 := by
    have hdist : t ∈ Metric.ball a δ := by
      rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1))]
      have hh := NNReal.coe_le_coe.2 (ht.2.trans (min_le_right _ _))
      rw [NNReal.coe_add,Real.coe_toNNReal _ (by positivity)] at hh
      linarith
    have hh := hball hdist
    exact ⟨hh.1.le,hh.2.le⟩
  obtain ⟨c,hc,hcb,hce⟩ := exists_trunc_extended_cot hR hRb hε
  let M := (2/ε+5).toNNReal
  have hcb' (v : ℝ) : |c v| ≤ (M:ℝ) := by rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 2/ε+5)]; exact hcb v
  obtain ⟨C,hC,hcmp⟩ := marked_left_comparison (q := q) (μ := μ) (l := l) (dr := dr) hr hR hRb hc hcb' hce (b-a)
  have hs : a+(b-a) ≤ T := by rw [add_tsub_cancel_of_le hab.le]; exact hbT
  have hleft := h.shift hq hs hV hR.continuous
  have hright := h'.shift hq hs hV' hR.continuous
  have htc (t : ℝ≥0) (ht : t ≤ b-a) : a+t ∈ Icc a b :=
    ⟨le_self_add,(add_le_add_right ht a).trans_eq (add_tsub_cancel_of_le hab.le)⟩
  have hEq (t : ℝ≥0) (ht : t ≤ b-a) : V (a+t)=V' (a+t) := by
    have hh := hcmp hleft hright (hV.comp (continuous_const.add continuous_id))
      (hV'.comp (continuous_const.add continuous_id)) (fun u hu => (hwindow _ (htc u hu)).1)
      (fun u hu => (hwindow _ (htc u hu)).2) t ht
    have hzero : ‖V (a+t)-V' (a+t)‖ ≤ 0 := by simpa only [add_zero,he,sub_self,norm_zero,mul_zero] using hh
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hzero (norm_nonneg _)))
  refine ⟨b,hab,hbT,fun t ht => ?_⟩
  have hh := hEq (t-a) (tsub_le_tsub_right ht.2 a)
  rwa [add_tsub_cancel_of_le ht.1] at hh

/-- Pathwise uniqueness of the extended marked equations from positive
initial width, throughout a finite deterministic horizon. -/
theorem marked_pair_uniqueness {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {rem : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 rem) (hRb : ∀ x, |rem x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+rem x)
    {B : Angle} {V V' : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r rem dr B V T) (h' : MarkedPairPath q μ l r rem dr B V' T)
    (hV : Continuous V) (hV' : Continuous V') (he : V 0=V' 0)
    (hwidth : 0 < (V 0).1+(V 0).2.1) : ∀ t ≤ T, V t=V' t := by
  classical
  refine agreement_of_local hV hV' he ?_
  intro a ha hcommon
  by_cases hy : 0 < (V a).2.1
  · exact marked_local_agreement_left hq hr dr hR hRb ha h h' hV hV' hcommon hy
  · have hs := hwidth.trans_le (h.width_growth hq hV hR.continuous hRp a ha.le).2
    have hx : 0 < (V a).1 := by linarith [le_of_not_gt hy]
    obtain ⟨b,hab,hbT,hb⟩ := marked_local_agreement_left hq hl dr.reflect hR hRb ha h.reflect h'.reflect
      (continuous_markedReflectState.comp hV) (continuous_markedReflectState.comp hV')
      (congrArg markedReflectState hcommon) hx
    refine ⟨b,hab,hbT,fun t ht => ?_⟩
    have hh := congrArg markedReflectState (hb t ht)
    simpa only [markedReflectState_involutive] using hh

end IGBlueprint.Lib.N21_1Pair
