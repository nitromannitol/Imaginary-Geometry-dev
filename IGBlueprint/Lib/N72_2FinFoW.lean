import IGBlueprint.Lib.N24_1FinWord
import IGBlueprint.Lib.N61_1B

/-!
# Node 72.2, FollowStep: the word of an opening

`word_legal`: it is legal if the circle word is. `side_right`, `side_left`: the marks and the sums of the word at a point of the line, read
on the circle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin


/-! ### The positions of the marks -/

/-- The position on the line of the point at the angle `x`. -/
def loc (o : Opening) (x : ℝ) : ℝ := o.z.im * Real.cot ((o.pivot - x) / 2) + o.z.re

section Word

variable {o : Opening} (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) (hord : o.a.ordered)
include hz

theorem loc_right {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < o.pivot) : loc o x < loc o y := by
  have hp := (pivot_spec o hz).1
  have := cot_lt (x := (o.pivot - y) / 2) (y := (o.pivot - x) / 2) (by linarith) (by linarith) (by linarith [hp.2])
  unfold loc
  nlinarith

theorem loc_left {x y : ℝ} (hx : o.pivot < x) (hxy : x < y) (hy : y ≤ 2 * Real.pi) : loc o x < loc o y := by
  have hp := (pivot_spec o hz).1
  have := cot_lt (x := (o.pivot - y) / 2 + (1 : ℤ) * Real.pi) (y := (o.pivot - x) / 2 + (1 : ℤ) * Real.pi) (by push_cast; linarith [hp.1])
    (by push_cast; linarith) (by push_cast; linarith)
  rw [WinDet.cot_add_int_mul_pi, WinDet.cot_add_int_mul_pi] at this
  unfold loc
  nlinarith

theorem loc_zero : loc o 0 = 0 := by unfold loc; rw [sub_zero, re_eq o hz]; ring

theorem loc_full : loc o (2 * Real.pi) = 0 := by
  unfold loc
  rw [show (o.pivot - 2 * Real.pi) / 2 = o.pivot / 2 + (-1 : ℤ) * Real.pi by push_cast; ring, WinDet.cot_add_int_mul_pi, re_eq o hz]; ring

include hm in
theorem location_loc (i : o.a.Idx) : o.location i = loc o (o.a.gap i) := location_eq o hz hm i

theorem inv_cis (hw : o.a.w = 0) {x : ℝ} (hx : cis x ≠ o.poleImage) : o.inv (cis x) = loc o x := by
  have hs : Real.sin ((th0 o - x) / 2) ≠ 0 := by
    intro h0
    apply hx
    rw [← (pivot_spec o hz).2]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    have : th0 o = x + k * (2 * Real.pi) := by linarith
    rw [this]
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, show (k : ℂ) * (2 * Real.pi) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [inv_eq o hx, mob_eq, ← (pivot_spec o hz).2, cay_cis hs, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  unfold loc
  rw [th0, hw, zero_add]

include hm hord

theorem cum_right (r : ℝ) : o.word.cum .right r =
    ∑ i : o.a.Idx, if (o.a.gap i < o.pivot ∧ loc o (o.a.gap i) ≤ r) then o.a.ρ i else 0 := by
  have h1 := sum_right o fun d => if |d.1| ≤ r then d.2 else 0
  refine Eq.trans (Eq.trans rfl h1) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : o.a.gap i < o.pivot
  · rw [ite_eq_left (show Rt o i from hi)]
    refine if_congr ?_ rfl rfl
    rw [abs_of_nonneg ((location_sign o hz hm hord i).1 hi), location_loc hz hm]
    exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  · rw [ite_eq_right (show ¬Rt o i from hi), ite_eq_right fun h => hi h.1]

theorem cum_left (r : ℝ) : o.word.cum .left r =
    ∑ i : o.a.Idx, if (o.pivot < o.a.gap i ∧ -r ≤ loc o (o.a.gap i)) then o.a.ρ i else 0 := by
  have h1 := sum_left o (gap_ne_pivot hz hm) fun d => if |d.1| ≤ r then d.2 else 0
  refine Eq.trans (Eq.trans rfl h1) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : o.a.gap i < o.pivot
  · rw [ite_eq_left (show Rt o i from hi), ite_eq_right fun h => lt_asymm hi h.1]
  · rw [ite_eq_right (show ¬Rt o i from hi)]
    have hi' : o.pivot < o.a.gap i := lt_of_le_of_ne (not_lt.1 hi) (gap_ne_pivot hz hm i).symm
    refine if_congr ?_ rfl rfl
    rw [abs_of_nonpos ((location_sign o hz hm hord i).2 hi), location_loc hz hm]
    exact ⟨fun h => ⟨hi', by linarith⟩, fun h => by linarith [h.2]⟩

theorem site_right (x : ℝ) : x ∈ o.word.sites .right ↔ ∃ i, o.a.gap i < o.pivot ∧ loc o (o.a.gap i) = x := by
  constructor
  · rintro ⟨b, hb⟩
    rw [N61_1.atSide_right] at hb
    obtain ⟨i, hi, he⟩ := List.mem_map.1 hb
    have h1 := (List.mem_filter.1 hi).2
    exact ⟨i, by simpa using h1, by rw [← location_loc hz hm]; exact congrArg Prod.fst he⟩
  · rintro ⟨i, hi, he⟩
    refine ⟨o.a.ρ i, ?_⟩
    rw [N61_1.atSide_right]
    exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp, by simpa using hi⟩, by rw [location_loc hz hm, he]⟩

theorem site_left (x : ℝ) : x ∈ o.word.sites .left ↔ ∃ i, o.pivot < o.a.gap i ∧ loc o (o.a.gap i) = x := by
  constructor
  · rintro ⟨b, hb⟩
    rw [N61_1.atSide_left] at hb
    obtain ⟨i, hi, he⟩ := List.mem_map.1 hb
    have h1 := (List.mem_filter.1 hi).2
    exact ⟨i, by simpa using h1, by rw [← location_loc hz hm]; exact congrArg Prod.fst he⟩
  · rintro ⟨i, hi, he⟩
    refine ⟨o.a.ρ i, ?_⟩
    rw [N61_1.atSide_left]
    exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp, by simpa using hi⟩, by rw [location_loc hz hm, he]⟩

omit hord in
/-- **The word of the opening is legal.** -/
theorem word_legal (ha : o.a.legal) : o.word.legal := by
  have hord := ha.1
  refine ⟨word_ordered o hz hm hord, fun s r _ => ?_⟩
  cases s
  · rw [cum_left hz hm hord]
    by_cases hne : (Finset.univ.filter fun i : o.a.Idx => o.pivot < o.a.gap i ∧ -r ≤ loc o (o.a.gap i)).Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun i => o.a.gap i) hne
      rw [Finset.mem_filter] at hj
      refine lt_of_lt_of_eq (ha.2 (o.a.gap j) (hord.2 j)).2 (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
      constructor
      · intro h
        refine ⟨hj.2.1.trans_le h, hj.2.2.trans ?_⟩
        rcases eq_or_lt_of_le h with h | h
        · rw [h]
        · exact (loc_left hz hj.2.1 h (hord.2 i).2).le
      · intro h
        exact hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩]
      norm_num
  · rw [cum_right hz hm hord]
    by_cases hne : (Finset.univ.filter fun i : o.a.Idx => o.a.gap i < o.pivot ∧ loc o (o.a.gap i) ≤ r).Nonempty
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun i => o.a.gap i) hne
      rw [Finset.mem_filter] at hj
      refine lt_of_lt_of_eq (ha.2 (o.a.gap j) (hord.2 j)).1 (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
      constructor
      · intro h
        refine ⟨h.trans_lt hj.2.1, le_trans ?_ hj.2.2⟩
        rcases eq_or_lt_of_le h with h | h
        · rw [h]
        · exact (loc_right hz (hord.2 i).1 h hj.2.1).le
      · intro h
        exact hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩]
      norm_num

/-- A point of the line at the angle `a`: its side, and the marks and the sums on this side. -/
theorem side_right (hw : o.a.w = 0) {y a : ℝ} (hy : 0 < y) (ha : a ∈ Ioo 0 (2 * Real.pi)) (hya : o.f y = cis a) :
    a < o.pivot ∧ (y ∈ o.word.sites .right ↔ ∃ i, o.a.gap i = a) ∧
      o.word.cum .right |y| = ∑ i : o.a.Idx, if o.a.gap i ≤ a then o.a.ρ i else 0 := by
  have hne : cis a ≠ o.poleImage := by rw [← hya]; exact f_ne_pole hz (by simp)
  have hyl : y = loc o a := by
    have h1 := inv_cis hz hw hne
    rw [← hya, inv_f hz (by simp)] at h1
    exact_mod_cast h1
  have hap : a ≠ o.pivot := fun h => hne (by rw [h, ← (pivot_spec o hz).2, th0, hw, zero_add])
  have hlt : a < o.pivot := by
    by_contra hc
    have h1 := loc_left hz (lt_of_le_of_ne (not_lt.1 hc) hap.symm) ha.2 le_rfl
    rw [loc_full hz, ← hyl] at h1
    exact lt_asymm hy h1
  have hmono : ∀ i, o.a.gap i < o.pivot → (loc o (o.a.gap i) ≤ loc o a ↔ o.a.gap i ≤ a) := fun i hi =>
    ⟨fun h => le_of_not_gt fun h1 => absurd (loc_right hz ha.1.le h1 hi) (not_lt.2 h), fun h => by
      rcases eq_or_lt_of_le h with h | h
      · rw [h]
      · exact (loc_right hz (hord.2 i).1 h hlt).le⟩
  refine ⟨hlt, ?_, ?_⟩
  · rw [site_right hz hm hord, hyl]
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, le_antisymm ((hmono i hi).1 h.le) (le_of_not_gt fun h1 => ?_)⟩
      exact absurd (loc_right hz (hord.2 i).1 h1 hlt) (by rw [h]; exact lt_irrefl _)
    · rintro ⟨i, h⟩
      exact ⟨i, by rw [h]; exact hlt, by rw [h]⟩
  · rw [cum_right hz hm hord, abs_of_pos hy]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    constructor
    · intro h; exact (hmono i h.1).1 (by rw [← hyl]; exact h.2)
    · intro h; exact ⟨h.trans_lt hlt, by rw [hyl]; exact (hmono i (h.trans_lt hlt)).2 h⟩

theorem side_left (hw : o.a.w = 0) {y a : ℝ} (hy : y < 0) (ha : a ∈ Ioo 0 (2 * Real.pi)) (hya : o.f y = cis a) :
    o.pivot < a ∧ (y ∈ o.word.sites .left ↔ ∃ i, o.a.gap i = a) ∧
      o.word.cum .left |y| = ∑ i : o.a.Idx, if a ≤ o.a.gap i then o.a.ρ i else 0 := by
  have hne : cis a ≠ o.poleImage := by rw [← hya]; exact f_ne_pole hz (by simp)
  have hyl : y = loc o a := by
    have h1 := inv_cis hz hw hne
    rw [← hya, inv_f hz (by simp)] at h1
    exact_mod_cast h1
  have hap : a ≠ o.pivot := fun h => hne (by rw [h, ← (pivot_spec o hz).2, th0, hw, zero_add])
  have hlt : o.pivot < a := by
    by_contra hc
    have h1 := loc_right hz le_rfl ha.1 (lt_of_le_of_ne (not_lt.1 hc) hap)
    rw [loc_zero hz, ← hyl] at h1
    exact lt_asymm hy h1
  have hmono : ∀ i, o.pivot < o.a.gap i → (loc o a ≤ loc o (o.a.gap i) ↔ a ≤ o.a.gap i) := fun i hi =>
    ⟨fun h => le_of_not_gt fun h1 => absurd (loc_left hz hi h1 ha.2.le) (not_lt.2 h), fun h => by
      rcases eq_or_lt_of_le h with h | h
      · rw [h]
      · exact (loc_left hz hlt h (hord.2 i).2).le⟩
  refine ⟨hlt, ?_, ?_⟩
  · rw [site_left hz hm hord, hyl]
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, le_antisymm (le_of_not_gt fun h1 => ?_) ((hmono i hi).1 h.ge)⟩
      exact absurd (loc_left hz hlt h1 (hord.2 i).2) (by rw [h]; exact lt_irrefl _)
    · rintro ⟨i, h⟩
      exact ⟨i, by rw [h]; exact hlt, by rw [h]⟩
  · rw [cum_left hz hm hord, abs_of_neg hy, neg_neg]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    constructor
    · intro h; exact (hmono i h.1).1 (by rw [← hyl]; exact h.2)
    · intro h; exact ⟨hlt.trans_le h, by rw [hyl]; exact (hmono i (hlt.trans_le h)).2 h⟩

end Word

end IGBlueprint.Lib.N72_2Fin.Fo
