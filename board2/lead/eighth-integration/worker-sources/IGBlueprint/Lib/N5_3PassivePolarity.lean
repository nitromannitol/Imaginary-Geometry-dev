import IGBlueprint.Lib.N5_3ShoreGeometry
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_5ZI
import IGBlueprint.Lib.N5_2Ready
import Mathlib.Data.List.Sort

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

/-- Inserting a passive force mark at any physical location preserves all
cumulatives, even when the location already carries nonzero marks. -/
theorem insert_passive {w : Word} (hw : w.legal) {side : Side} {x : ℝ} (hx : x ∈ side.ray) :
    ∃ v : Word, v.legal ∧ (x,0) ∈ v.atSide side ∧
      ∀ s r, v.cum s r = w.cum s r := by
  let v : Word := if side = .left then
    ⟨((x,0)::w.left).mergeSort (fun a b => decide (b.1 ≤ a.1)),w.right⟩
    else ⟨w.left,((x,0)::w.right).mergeSort (fun a b => decide (a.1 ≤ b.1))⟩
  have hleft := (N7_1K.ordered_iff w).1 hw.1
  have ho : v.ordered := by
    rw [N7_1K.ordered_iff]
    cases hs : side with
    | left =>
      have hx' : x ≤ 0 := (show x < 0 by simpa [hs,Side.ray,Side.sign] using hx).le
      have he : v.left = ((x,0)::w.left).mergeSort (fun a b => decide (b.1 ≤ a.1)) := by simp [v,hs]
      have he' : v.right = w.right := by simp [v,hs]
      rw [he,he']
      refine ⟨⟨?_,?_⟩,hleft.2⟩
      · have h := List.pairwise_mergeSort (le := fun (a b : ℝ × ℝ) => decide (b.1 ≤ a.1))
          (fun a b c hab hbc => by simp_all only [decide_eq_true_eq]; exact hbc.trans hab)
          (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total ..) ((x,0)::w.left)
        simpa only [decide_eq_true_eq] using h
      · intro m hm
        rcases List.mem_cons.1 (List.mem_mergeSort.1 hm) with rfl|h
        · exact hx'
        · exact hleft.1.2 _ h
    | right =>
      have hx' : 0 ≤ x := (show 0 < x by simpa [hs,Side.ray,Side.sign] using hx).le
      have he : v.right = ((x,0)::w.right).mergeSort (fun a b => decide (a.1 ≤ b.1)) := by simp [v,hs]
      have he' : v.left = w.left := by simp [v,hs]
      rw [he,he']
      refine ⟨hleft.1,?_ ,?_⟩
      · have h := List.pairwise_mergeSort (le := fun (a b : ℝ × ℝ) => decide (a.1 ≤ b.1))
          (fun a b c hab hbc => by simp_all only [decide_eq_true_eq]; exact hab.trans hbc)
          (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total ..) ((x,0)::w.right)
        simpa only [decide_eq_true_eq] using h
      · intro m hm
        rcases List.mem_cons.1 (List.mem_mergeSort.1 hm) with rfl|h
        · exact hx'
        · exact hleft.2.2 _ h
  have hc (s : Side) (r : ℝ) : v.cum s r = w.cum s r := by
    rw [N14_1.cum_list',N14_1.cum_list']
    cases hs : side <;> cases s <;> simp only [v,hs,if_pos rfl,if_neg (by decide : Side.right ≠ Side.left),Word.atSide,Side.select,if_true,if_false]
    · rw [((List.mergeSort_perm ((x,0)::w.left) _).map _).sum_eq]
      simp
    · rw [((List.mergeSort_perm ((x,0)::w.right) _).map _).sum_eq]
      simp
  refine ⟨v,⟨ho,fun s r hr => by rw [hc]; exact hw.2 s r hr⟩,?_,hc⟩
  cases hs : side <;> simp [v,hs,Word.atSide,Side.select,List.mem_mergeSort]

/-- Every fixed nonseed shore point is polar for an ordinary legal word,
including the raywise level-line endpoint k = 4. -/
theorem ae_ordinary_word_polar {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {side : Side} {x : ℝ} (hx : x ∈ side.ray) :
    ∀ᵐ c ∂chordal k w, realPt x ∉ c.trace := by
  obtain ⟨v,hv,hmark,hcum⟩ := insert_passive hw hx
  have he := N14_1.chordal_eq_of_cum hk.1 hv.1 hw.1 (fun s r _ => hcum s r)
  rw [←he]
  have hcrit : crit k ≤ -2 := by unfold crit; linarith [hk.2]
  have hgood := N4_5I.C3a k v hk (N5_2.ready_of_legal hv) hv
  cases hs : side with
  | left =>
    have hl : (x,0) ∈ v.left := by simpa [hs,Word.atSide,Side.select] using hmark
    obtain ⟨j,hj⟩ := List.mem_iff_get.1 hl
    have hj' : v.xL j = x := congrArg Prod.fst hj
    have h := N15_2.novisit_left hk.1 hv.1 j (by rw [hj']; simpa [hs,Side.ray,Side.sign] using hx)
      (fun r hr _ => hv.2 _ _ hr) (hcrit.trans_lt (hv.2 _ _ (abs_nonneg _)))
    rw [hj'] at h
    filter_upwards [h,hgood] with c hc hg
    exact hc hg.2.2.1
  | right =>
    have hr : (x,0) ∈ v.right := by simpa [hs,Word.atSide,Side.select] using hmark
    obtain ⟨j,hj⟩ := List.mem_iff_get.1 hr
    have hj' : v.xR j = x := congrArg Prod.fst hj
    have hp : 0 < v.xR j := by rw [hj']; simpa [hs,Side.ray,Side.sign] using hx
    have h := N15_3.novisit_right hk.1 hv.1 j hp
      (fun r hr _ => hv.2 _ _ hr) (hcrit.trans_lt (hv.2 _ _ hp.le))
    rw [hj'] at h
    filter_upwards [h,hgood] with c hc hg
    exact hc hg.2.2.1

/-- Legal ordinary holders have simple chords and dense component gaps
on either shore, simultaneously for every rational point of that shore. -/
theorem ae_ordinary_holder {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (side : Side) :
    ∀ᵐ c ∂chordal k w, (c.Simple ∧ halfChord c) ∧ SideThin side c := by
  have h (x : ℚ) : ∀ᵐ c ∂chordal k w, (x : ℝ) ∈ side.ray → realPt x ∉ c.trace := by
    by_cases hx : (x : ℝ) ∈ side.ray
    · exact (ae_ordinary_word_polar hk hw hx).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hx h).elim
  filter_upwards [N4_5I.C3a k w hk (N5_2.ready_of_legal hw) hw,ae_all_iff.2 h] with c hc ht
  exact ⟨⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩,ht⟩

end IGBlueprint.Lib.N5_3
