import IGBlueprint.Lib.N14_1Cum

/-! The finite marked boundary readings and their initial values. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N14_1

theorem eventually_cum_zero (w : Word) (s : Side) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), w.cum s r = w.cum s 0 := by
  have hfin : ((w.atSide s).toFinset : Set (ℝ × ℝ)).Finite := Finset.finite_toSet _
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ ((w.atSide s).toFinset : Set (ℝ × ℝ)),
      (|m.1| ≤ r ↔ |m.1| ≤ 0) := by
    refine (Filter.eventually_all_finite hfin).2 fun m _ => ?_
    rcases (abs_nonneg m.1).lt_or_eq with h | h
    · filter_upwards [Ioo_mem_nhdsGT h] with r hr
      exact ⟨fun h' => absurd h' (not_le.2 hr.2), fun h' => absurd h' (not_le.2 h)⟩
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : (0 : ℝ) < r := hr
      rw [← h]
      exact ⟨fun _ => le_rfl, fun _ => this.le⟩
  filter_upwards [hall] with r hr
  rw [cum_list', cum_list']
  congr 1
  refine List.map_congr_left fun m hm => if_congr (hr m (List.mem_toFinset.2 hm)) rfl rfl

/-- Away from the actual finite jump set the two boundary heights can be
read using the inclusive force cumulatives. -/
theorem heights_of_unmarked_cum {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    w.heights k x = if x < 0 then -lam k*(1+w.cum .left |x|)
      else lam k*(1+w.cum .right |x|) := by
  rw [N7_1H.heights_eq]
  by_cases h : x < 0
  · rw [if_pos h,if_pos h,abs_of_neg h,cum_list']
    change -(Real.pi/Real.sqrt k)*(1+(w.left.map fun m => if x < m.1 then m.2 else 0).sum) =
      -lam k*(1+(w.left.map fun m => if |m.1| ≤ -x then m.2 else 0).sum)
    have he : (w.left.map fun m => if x < m.1 then m.2 else 0) =
        w.left.map fun m => if |m.1| ≤ -x then m.2 else 0 := by
      refine List.map_congr_left fun m hm => ?_
      have hm0 := left_nonpos hw hm
      have hne : m.1 ≠ x := by
        intro he
        obtain ⟨i,hi⟩ := List.mem_iff_get.1 hm
        exact hx (he ▸ (hi ▸ mem_marks_left w i))
      rw [abs_of_nonpos hm0]
      have hiff : x < m.1 ↔ -m.1 ≤ -x := by
        constructor
        · intro h'
          linarith
        · intro h'
          exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
      exact if_congr hiff rfl rfl
    rw [he]
    rfl
  · rw [if_neg h,if_neg h,abs_of_nonneg (le_of_not_gt h),cum_list']
    change (Real.pi/Real.sqrt k)*(1+(w.right.map fun m => if m.1 ≤ x then m.2 else 0).sum) =
      lam k*(1+(w.right.map fun m => if |m.1| ≤ x then m.2 else 0).sum)
    have he : (w.right.map fun m => if m.1 ≤ x then m.2 else 0) =
        w.right.map fun m => if |m.1| ≤ x then m.2 else 0 :=
      List.map_congr_left fun m hm => by rw [abs_of_nonneg (right_nonneg hw hm)]
    rw [he]
    rfl

end IGBlueprint.Lib.N14_1
