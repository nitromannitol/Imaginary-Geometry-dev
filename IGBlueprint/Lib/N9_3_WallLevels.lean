import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra

set_option autoImplicit false

/-! 9.3/33. Bounds on all levels of a wall from an almost everywhere bound. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib

theorem exists_of_ae_pos {p : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), p t) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∃ t ∈ Ioo a b, p t := by
  by_contra hne
  push Not at hne
  have h' := ae_iff.1 ((ae_restrict_iff' measurableSet_Ioi).1 h)
  have h0 : volume (Ioo a b) = 0 := measure_mono_null (fun t ht =>
    show ¬(t ∈ Ioi (0:ℝ) → p t) from fun hp => hne t ht (hp (ha.trans_lt ht.1))) h'
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

theorem right_const (u : Wall) (r : ℝ) : ∀ᶠ t in 𝓝[>] r, u.val t = u.val r := by
  have h : ∀ᶠ t in 𝓝[>] r, ∀ i : u.Idx, (u.pos i ≤ t ↔ u.pos i ≤ r) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : u.pos i ≤ r
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true (hi.trans (le_of_lt ht)) hi
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hi))] with t ht
      exact iff_of_false (not_le.2 ht) hi
  filter_upwards [h] with t ht
  unfold Wall.val
  congr 1
  exact Finset.sum_congr rfl fun i _ => if_congr (ht i) rfl rfl

theorem left_const (u : Wall) (r : ℝ) : ∀ᶠ t in 𝓝[<] r, u.val t = u.prior r := by
  have h : ∀ᶠ t in 𝓝[<] r, ∀ i : u.Idx, (u.pos i ≤ t ↔ u.pos i < r) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : u.pos i < r
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hi)] with t ht
      exact iff_of_true (le_of_lt ht) hi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_false (not_le.2 (lt_of_lt_of_le ht (not_lt.1 hi))) hi
  filter_upwards [h] with t ht
  unfold Wall.val Wall.prior
  congr 1
  exact Finset.sum_congr rfl fun i _ => if_congr (ht i) rfl rfl

/-- A value of a wall is its bottom value or its value at the last mark passed. -/
theorem val_at_max {v : Wall} (hv : v.valid) (r : ℝ) :
    (∀ i, r < v.pos i) ∨ ∃ i, v.pos i ≤ r ∧ v.val r = v.val (v.pos i) := by
  by_cases hne : (Finset.univ.filter fun i : v.Idx => v.pos i ≤ r).Nonempty
  · right
    set i := (Finset.univ.filter fun i : v.Idx => v.pos i ≤ r).max' hne with hi
    have hir : v.pos i ≤ r := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    refine ⟨i, hir, ?_⟩
    unfold Wall.val
    congr 1
    refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun h => ?_, fun h => h.trans hir⟩ rfl rfl
    exact hv.1.monotone (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
  · left
    intro i
    by_contra h
    exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, not_lt.1 h⟩⟩

theorem WallLevels {u : Wall} (hu : u.valid) {B : ℝ}
    (h : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), |u.val r| ≤ B) :
    |u.top| ≤ B ∧ (∀ r : ℝ, 0 ≤ r → |u.val r| ≤ B) ∧ ∀ i, |u.prior (u.pos i)| ≤ B := by
  have hall : ∀ r : ℝ, 0 ≤ r → |u.val r| ≤ B := by
    intro r hr
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (right_const u r)
    obtain ⟨t, ht, hp⟩ := exists_of_ae_pos h hr hb
    have e : u.val t = u.val r := hsub ht
    rwa [e] at hp
  refine ⟨?_, hall, fun i => ?_⟩
  · have hsum : 0 ≤ ∑ i, u.pos i := Finset.sum_nonneg fun i _ => (hu.2 i).le
    have e : u.val (∑ i, u.pos i) = u.top := N7_2Algebra.Wall.val_of_ge_pos fun i =>
      Finset.single_le_sum (fun j _ => (hu.2 j).le) (Finset.mem_univ i)
    rw [← e]
    exact hall _ hsum
  · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (left_const u (u.pos i))
    obtain ⟨t, ht, hp⟩ := exists_of_ae_pos h (le_max_right l 0)
      (max_lt hl (hu.2 i))
    have e : u.val t = u.prior (u.pos i) :=
      hsub ⟨(le_max_left l 0).trans_lt ht.1, ht.2⟩
    rwa [e] at hp

end IGBlueprint.Lib.N9_3
