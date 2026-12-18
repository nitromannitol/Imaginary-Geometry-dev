import IGBlueprint.Lib.N21_1PairCode
import InteractingSLE.Spec.Sec2.AssemblyRelation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

/-- The existence of a zero of a nonnegative continuous real path on a
compact initial interval is a measurable condition on a family of
jointly measurable paths. -/
theorem measurableSet_exists_zero_on {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0 → ℝ} (hf : ∀ t, Measurable (fun x => f x t))
    (hc : ∀ x, Continuous (f x)) (hn : ∀ x t, 0 ≤ f x t) (T : ℝ≥0) :
    MeasurableSet {x | ∃ t ≤ T, f x t=0} := by
  have he : {x | ∃ t ≤ T, f x t=0} =
      ⋂ n : ℕ, ⋃ j : ℕ, ⋃ k : ℕ, {x | dyad j k ≤ T ∧ f x (dyad j k)<1/((n:ℝ)+1)} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
    constructor
    · rintro ⟨t,ht,ht0⟩ n
      have hlim := ((hc x).continuousAt (x := t)).tendsto.comp (tendsto_dyad_flr t)
      rw [ht0] at hlim
      obtain ⟨j,hj⟩ := (hlim.eventually_lt_const (by positivity : 0 < 1/((n:ℝ)+1))).exists
      exact ⟨j,flr j t,(dyad_flr_le j t).trans ht,hj⟩
    · intro h
      have hne : (Icc (0:ℝ≥0) T).Nonempty := ⟨0,zero_le,zero_le⟩
      obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn hne (hc x).continuousOn
      refine ⟨t,ht.2,le_antisymm ?_ (hn x t)⟩
      by_contra hn'
      have hpos : 0 < f x t := lt_of_not_ge hn'
      have hlim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
      obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hpos).exists
      obtain ⟨j,k,ht',hb⟩ := h n
      exact (not_lt_of_ge (hmin (show dyad j k ∈ Icc 0 T from ⟨zero_le,ht'⟩))) (hb.trans hn)
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (measurableSet_lt (hf _) measurable_const)

/-- The finite exact contact-pattern test is a closed constraint after
a positive lower bound is placed on all excluded labels' distances. -/
def contactScore (a : CircleWord) (G : Finset a.Idx) (e d : ℝ) (c : RadialCode) (t : ℝ≥0) : ℝ :=
  ∑ i : a.Idx, if i ∈ G then |(decodeRadial c).gap a i t-e| else max 0 (d-|(decodeRadial c).gap a i t-e|)

theorem contactScore_nonneg (a : CircleWord) (G : Finset a.Idx) (e d : ℝ) (c : RadialCode) (t : ℝ≥0) :
    0 ≤ contactScore a G e d c t := by
  unfold contactScore
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem contactScore_zero_iff (a : CircleWord) (G : Finset a.Idx) (e d : ℝ) (c : RadialCode) (t : ℝ≥0) :
    contactScore a G e d c t=0 ↔
      (∀ i ∈ G, (decodeRadial c).gap a i t=e) ∧ (∀ i ∉ G, d ≤ |(decodeRadial c).gap a i t-e|) := by
  unfold contactScore
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> positivity)]
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h i (Finset.mem_univ i)
      simpa only [hi,if_true,abs_eq_zero,sub_eq_zero] using hh
    · intro i hi
      have hh := h i (Finset.mem_univ i)
      simp only [hi,if_false] at hh
      exact sub_nonpos.1 ((le_max_right _ _).trans_eq hh)
  · rintro ⟨h,h'⟩ i _
    by_cases hi : i ∈ G
    · simp [hi,h i hi]
    · simp [hi,max_eq_left (sub_nonpos.2 (h' i hi))]

theorem continuous_contactScore (a : CircleWord) (G : Finset a.Idx) (e d : ℝ) (c : RadialCode) :
    Continuous (contactScore a G e d c) := by
  have hc := decodeRadial_continuous c
  have hg (i : a.Idx) : Continuous ((decodeRadial c).gap a i) := ((hc.2 _).add continuous_const).sub hc.1
  unfold contactScore
  apply continuous_finset_sum
  intro i _
  by_cases hi : i ∈ G
  · simp only [hi,if_true]; exact ((hg i).sub continuous_const).abs
  · simp only [hi,if_false]; exact continuous_const.max (continuous_const.sub ((hg i).sub continuous_const).abs)

set_option maxHeartbeats 500000 in
theorem measurable_contactScore (a : CircleWord) (G : Finset a.Idx) (e d : ℝ) (t : ℝ≥0) :
    Measurable (fun c => contactScore a G e d c t) := by
  have hg (i : a.Idx) : Measurable (fun c => (decodeRadial c).gap a i t) :=
    (measurable_decodeRadial_gap a i).comp (measurable_id.prodMk measurable_const)
  unfold contactScore
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hi : i ∈ G
  · simp only [hi,if_true]; exact (continuous_abs.measurable.comp ((hg i).sub_const e))
  · simp only [hi,if_false]; exact measurable_const.max (measurable_const.sub (continuous_abs.measurable.comp ((hg i).sub_const e)))

end IGBlueprint.Lib.N21_1Pair
