import IGBlueprint.Lib.N14_1PocketBoundary
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N7_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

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

/-- A finite word and its adjacent word with the same two initial readings
have precisely the same marked boundary data on a sufficiently small
physical neighborhood of the opening. -/
theorem exists_initial_word_match {w : Word} (hw : w.ordered) (k : ℝ) :
    let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
    ∃ δ > 0, ∀ x ∈ Ioo (-δ) δ,
      (x ∈ w.marks ↔ x ∈ v.marks) ∧ (x ∉ w.marks → w.heights k x = v.heights k x) := by
  intro v
  have hfinite : (w.marks \ {0}).Finite := (N7_1H.finite_marks w).subset sdiff_subset
  have hne : (0 : ℝ) ∉ w.marks \ {0} := fun h => h.2 rfl
  obtain ⟨ε,hε,hεb⟩ := Metric.isOpen_iff.1 hfinite.isClosed.isOpen_compl 0 hne
  have hzero := (eventually_cum_zero w .left).and (eventually_cum_zero w .right)
  obtain ⟨ζ,hζ,hζb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hzero)
  let δ := min ε ζ
  refine ⟨δ,lt_min hε hζ,fun x hx => ?_⟩
  have hxd : dist x 0 < δ := by rw [Real.dist_eq,sub_zero,abs_lt]; exact hx
  have hxb : x ∈ ball (0 : ℝ) ε := hxd.trans_le (min_le_left _ _)
  have hmarked (hx' : x ∈ w.marks) : x = 0 := by
    by_contra h0
    exact hεb hxb ⟨hx',h0⟩
  have hzero' : (0 : ℝ) ∈ w.marks := mem_insert _ _
  have hmarks : x ∈ w.marks ↔ x ∈ v.marks := by
    rw [show v.marks = {0} from N6_3Nest.adj_marks _ _,mem_singleton_iff]
    exact ⟨hmarked,fun he => he ▸ hzero'⟩
  refine ⟨hmarks,fun hx' => ?_⟩
  have hx0 : x ≠ 0 := fun he => hx' (he ▸ hzero')
  have hxabs : 0 < |x| := abs_pos.2 hx0
  have habs : dist (|x| : ℝ) 0 < ζ := by
    rw [Real.dist_eq,sub_zero,abs_abs]
    exact (show |x| < δ by simpa only [Real.dist_eq,sub_zero] using hxd).trans_le (min_le_right _ _)
  have hcum := hζb habs hxabs
  rw [heights_of_unmarked_cum hw k hx',show v.heights k x =
      if x < 0 then -lam k*(1+w.cum .left 0) else lam k*(1+w.cum .right 0) from
    N6_3Nest.adj_heights _ _ _ _]
  rw [hcum.1,hcum.2]

/-- On one deterministic nested half-disk the actual legal word and its
adjacent extension satisfy the matching-launch hypotheses of 4.1. -/
theorem exists_initial_matching_launch {w : Word} (hw : w.legal) (k : ℝ) :
    let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
    ∃ ρ > 0, let N := N6_3Nest.semiNest ρ
      N.valid ∧ (N37_3.idLaunch w).valid N ∧ (N37_3.idLaunch v).valid N ∧
      (N37_3.idLaunch w).matchesOn N k (N37_3.idLaunch v) := by
  intro v
  obtain ⟨δ,hδ,hmatch⟩ := exists_initial_word_match hw.1 k
  let ρ := δ/4
  have hρ : 0 < ρ := by positivity
  have hN := N6_3Nest.semiNest_valid hρ
  have hv : v.legal := N7_1.legal_adj (hw.2 .left 0 le_rfl) (hw.2 .right 0 le_rfl)
  refine ⟨ρ,hρ,hN,N37_3.idLaunch_valid hN (N5_2.ready_of_legal hw),
    N37_3.idLaunch_valid hN (N5_2.ready_of_legal hv),?_⟩
  intro x hx
  have hx' : x ∈ Ioo (-δ) δ := by
    change x ∈ Ioo (-(3*ρ)) (3*ρ) at hx
    exact ⟨by dsimp [ρ] at hx; linarith [hx.1],by dsimp [ρ] at hx; linarith [hx.2]⟩
  obtain ⟨hm,hh⟩ := hmatch x hx'
  exact ⟨hm,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,hh⟩

end IGBlueprint.Lib.N14_1
