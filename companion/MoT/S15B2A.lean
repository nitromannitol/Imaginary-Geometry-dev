import Mathlib

/-!
# 15.B2, part A: two facts about lengths, without surfaces

* `clock_cont`, `clock_mono`: the mass of `(-∞, v)` for a measure on the times without atoms is a continuous, strictly increasing clock.
* `dense_intervals`: intervals of lengths which follow each other in the order of labels, with finite prefixes and infinite total, are dense
  in `[0,∞]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace MoT.S15B2

/-! ## The clock of a measure on the times -/

section Clock

variable {ν : Measure ℝ}

theorem clock_monotone (ν : Measure ℝ) : Monotone fun v => ν (Iio v) := fun _ _ h => measure_mono (Iio_subset_Iio h)

theorem clock_mono (hfin : ∀ v < (1 : ℝ), ν (Iio v) < ⊤) (hpos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) :
    StrictMonoOn (fun v => ν (Iio v)) (Icc 0 1) := fun a ha b hb hab => by
  have h1 : ν (Iio a) + ν (Ioo a b) ≤ ν (Iio b) := by
    have hd : Disjoint (Iio a) (Ioo a b) := disjoint_left.2 fun x h h' => lt_asymm (show x < a from h) h'.1
    rw [← measure_union hd measurableSet_Ioo]
    exact measure_mono (union_subset (Iio_subset_Iio hab.le) fun x h => h.2)
  exact (ENNReal.lt_add_right (hfin a (hab.trans_le hb.2)).ne (hpos a b ha.1 hab hb.2).ne').trans_le h1

theorem clock_left (ν : Measure ℝ) (v : ℝ) : ContinuousWithinAt (fun v => ν (Iio v)) (Iio v) v := by
  have h := (clock_monotone ν).tendsto_nhdsLT v
  have e : sSup ((fun v => ν (Iio v)) '' Iio v) = ν (Iio v) := by
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨w, hw, rfl⟩; exact clock_monotone ν (le_of_lt hw)
    · obtain ⟨u, hu, hu', hlim⟩ := exists_seq_strictMono_tendsto v
      have e1 : Iio v = ⋃ n, Iio (u n) := by
        ext x
        simp only [mem_Iio, mem_iUnion]
        exact ⟨fun hx => (hlim.eventually (lt_mem_nhds hx)).exists, fun ⟨n, hn⟩ => lt_trans hn (hu' n)⟩
      have e3 : ν (Iio v) = ⨆ n, ν (Iio (u n)) := by
        rw [e1, (show Monotone fun n => Iio (u n) from fun _ _ h => Iio_subset_Iio (hu.monotone h)).measure_iUnion]
      rw [e3]
      exact iSup_le fun n => le_sSup ⟨u n, hu' n, rfl⟩
  rw [e] at h
  exact h

theorem clock_right (h0 : ∀ v, ν {v} = 0) (hfin : ∀ v < (1 : ℝ), ν (Iio v) < ⊤) {v : ℝ} (hv : v < 1) :
    ContinuousWithinAt (fun v => ν (Iio v)) (Ioi v) v := by
  have h := tendsto_measure_biInter_gt (μ := ν) (s := fun r : ℝ => Iio r) (a := v)
    (fun r _ => measurableSet_Iio.nullMeasurableSet) (fun i j _ hij => Iio_subset_Iio hij)
    ((exists_between hv).imp fun r hr => ⟨hr.1, (hfin r hr.2).ne⟩)
  have e : ⋂ r > v, Iio r = Iic v := by
    ext x
    simp only [mem_iInter, mem_Iio, mem_Iic]
    exact ⟨fun H => le_of_forall_gt fun r hr => H r hr, fun H r hr => lt_of_le_of_lt H hr⟩
  have e2 : ν (Iic v) = ν (Iio v) := by
    rw [← Iio_union_right]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero])) (measure_mono subset_union_left)
  rw [e, e2] at h
  exact h

/-- The clock of a measure without atoms is continuous up to the end, also if the total mass is infinite. -/
theorem clock_cont (h0 : ∀ v, ν {v} = 0) (hfin : ∀ v < (1 : ℝ), ν (Iio v) < ⊤) :
    ContinuousOn (fun v => ν (Iio v)) (Icc 0 1) := by
  intro v hv
  rcases hv.2.eq_or_lt with rfl | hv1
  · refine (continuousWithinAt_Iio_iff_Iic.1 (clock_left ν 1)).mono fun x hx => hx.2
  · exact (continuousAt_iff_continuous_left'_right'.2 ⟨clock_left ν v, clock_right h0 hfin hv1⟩).continuousWithinAt

end Clock

/-! ## Intervals in the order of the labels -/

/-- **Intervals which follow each other are dense.** `N i` is the length of the interval `i`, `f i` its label. All prefixes are finite, the total
is infinite; nothing is asked of the order of the labels. -/
theorem dense_intervals {J : Set ℕ} {f : ℕ → ℝ} (hf : InjOn f J) {N : ℕ → ℝ≥0∞} (h0 : ∀ i ∈ J, 0 < N i)
    (hS : ∀ i ∈ J, (∑' j, if j ∈ J ∧ f j < f i then N j else 0) < ⊤) (hT : (∑' j, if j ∈ J then N j else 0) = ⊤) :
    Dense (⋃ i ∈ J, Ioo (∑' j, if j ∈ J ∧ f j < f i then N j else 0) ((∑' j, if j ∈ J ∧ f j < f i then N j else 0) + N i)) := by
  set S : ℕ → ℝ≥0∞ := fun i => ∑' j, if j ∈ J ∧ f j < f i then N j else 0 with hSd
  refine dense_of_exists_between fun a b hab => ?_
  by_contra hno
  have hsplit : ∀ i ∈ J, S i + N i ≤ a ∨ b ≤ S i := fun i hi => by
    by_contra! h
    have h1 : S i < S i + N i := ENNReal.lt_add_right (hS i hi).ne (h0 i hi).ne'
    obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt (lt_min hab h.1) (lt_min h.2 h1) : max a (S i) < min b (S i + N i))
    exact hno ⟨c, mem_iUnion₂.2 ⟨i, hi, (le_max_right _ _).trans_lt hc1, hc2.trans_le (min_le_right _ _)⟩,
      (le_max_left _ _).trans_lt hc1, hc2.trans_le (min_le_left _ _)⟩
  -- the sum over the intervals below `a`
  have hA : (∑' j, if j ∈ J ∧ S j + N j ≤ a then N j else 0) ≤ a := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rw [← Finset.sum_filter]
    set F' := F.filter fun j => j ∈ J ∧ S j + N j ≤ a
    rcases F'.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]; exact zero_le
    obtain ⟨i, hi, hmax⟩ := F'.exists_max_image f h
    have hi' := (Finset.mem_filter.1 hi).2
    refine le_trans ?_ hi'.2
    rw [← Finset.sum_erase_add _ _ hi]
    gcongr
    refine le_trans ?_ (ENNReal.sum_le_tsum (F'.erase i))
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hji, hj'⟩ := Finset.mem_erase.1 hj
    have hj2 := (Finset.mem_filter.1 hj').2
    rw [ite_eq_left ⟨hj2.1, lt_of_le_of_ne (hmax j hj') fun e => hji (hf hj2.1 hi'.1 e)⟩]
  by_cases hB : ∃ i ∈ J, b ≤ S i
  swap
  · have : (∑' j, if j ∈ J then N j else 0) ≤ a := by
      refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) hA
      by_cases hj : j ∈ J
      · rw [ite_eq_left hj, ite_eq_left ⟨hj, (hsplit j hj).resolve_right fun h => hB ⟨j, hj, h⟩⟩]
      · rw [ite_eq_right hj]; exact zero_le
    rw [hT] at this
    exact absurd (this.trans_lt hab) (not_lt.2 le_top)
  obtain ⟨i₀, hi₀, hb₀⟩ := hB
  -- the sum over the intervals above `b` with label below that of `i₀` has small tails
  set g : ℕ → ℝ≥0∞ := fun j => if j ∈ J ∧ f j < f i₀ then N j else 0 with hg
  have hε : 0 < b - a := tsub_pos_of_lt hab
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero (f := g) (hS i₀ hi₀).ne).eventually (gt_mem_nhds hε)).exists
  set F' := insert i₀ (F.filter fun j => j ∈ J ∧ b ≤ S j)
  obtain ⟨i, hi, hmin⟩ := F'.exists_min_image f ⟨i₀, Finset.mem_insert_self _ _⟩
  have hiJ : i ∈ J ∧ b ≤ S i := by
    rcases Finset.mem_insert.1 hi with rfl | h
    exacts [⟨hi₀, hb₀⟩, (Finset.mem_filter.1 h).2]
  have hle : S i ≤ a + ∑' j : {j // j ∉ F}, g j := by
    have e : ∑' j : {j // j ∉ F}, g j = ∑' j, if j ∉ F then g j else 0 := by
      exact (tsum_subtype {j | j ∉ F} g).trans (tsum_congr fun j => by simp [indicator])
    rw [e]
    refine le_trans ?_ (add_le_add hA le_rfl)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : j ∈ J ∧ f j < f i
    swap
    · rw [ite_eq_right hj]; exact zero_le
    rw [ite_eq_left hj]
    rcases hsplit j hj.1 with h | h
    · rw [ite_eq_left ⟨hj.1, h⟩]; exact le_self_add
    · have h1 : j ∉ F := fun h' => absurd (hmin j (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h', hj.1, h⟩))) (not_le.2 hj.2)
      have h2 : f j < f i₀ := hj.2.trans_le (hmin i₀ (Finset.mem_insert_self _ _))
      refine le_add_of_nonneg_of_le zero_le ?_
      rw [ite_eq_left h1, hg]
      simp only
      rw [ite_eq_left ⟨hj.1, h2⟩]
  have h1 : S i < b := by
    refine hle.trans_lt ?_
    calc a + ∑' j : {j // j ∉ F}, g j < a + (b - a) := ENNReal.add_lt_add_left hab.ne_top hF
      _ = b := add_tsub_cancel_of_le hab.le
  exact absurd hiJ.2 (not_le.2 h1)

end MoT.S15B2
