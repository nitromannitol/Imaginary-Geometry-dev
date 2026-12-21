import IGBlueprint.Lib.N14_1PocketFieldLaw
import IGBlueprint.Lib.N4_5ZI
import Mathlib.Data.List.Sort

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

/-- A finite force threshold on the physical shore becomes its inverse
image in the pocket, the initial mark if it is before the exposed base,
or no mark if it lies beyond the exposed base. -/
def pullThreshold (F : ℝ → ℝ) (x : ℝ) : Option ℝ :=
  if h : ∃ r ∈ Ioi (0 : ℝ), F r = x then some (Classical.choose h)
  else if ∀ r ∈ Ioi (0 : ℝ), x < F r then some 0 else none

theorem pullThreshold_spec {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0)) (x : ℝ) :
    (∃ r ∈ Ioi (0 : ℝ), F r = x ∧ pullThreshold F x = some r) ∨
    (pullThreshold F x = some 0 ∧ ∀ r ∈ Ioi (0 : ℝ), x < F r) ∨
    (pullThreshold F x = none ∧ ∀ r ∈ Ioi (0 : ℝ), F r < x) := by
  by_cases h : ∃ r ∈ Ioi (0 : ℝ), F r = x
  · exact Or.inl ⟨_,(Classical.choose_spec h).1,(Classical.choose_spec h).2,by rw [pullThreshold,dif_pos h]⟩
  by_cases h' : ∀ r ∈ Ioi (0 : ℝ), x < F r
  · exact Or.inr (Or.inl ⟨by rw [pullThreshold,dif_neg h,if_pos h'],h'⟩)
  refine Or.inr (Or.inr ⟨by rw [pullThreshold,dif_neg h,if_neg h'],?_⟩)
  push Not at h'
  obtain ⟨r,hr,hle⟩ := h'
  intro q hq
  by_contra! hn
  have hpre : IsPreconnected (F '' Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).isPreconnected.image F hc
  exact h (hpre.Icc_subset (mem_image_of_mem _ hr) (mem_image_of_mem _ hq) ⟨hle,hn⟩)

/-- A transported weight contributes at a positive pocket radius exactly
when its physical mark is before the corresponding base point. -/
theorem pullThreshold_read {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    (x a r : ℝ) (hr : 0 < r) :
    (match pullThreshold F x with | some q => if q ≤ r then a else 0 | none => 0) =
      if x ≤ F r then a else 0 := by
  rcases pullThreshold_spec hc hm x with ⟨q,hq,he,hq'⟩ | ⟨hh,hlt⟩ | ⟨hh,hlt⟩
  · rw [hq',←he]
    exact if_congr (hm.le_iff_le hq hr).symm rfl rfl
  · rw [hh]
    change (if (0 : ℝ) ≤ r then a else 0) = _
    rw [if_pos hr.le,if_pos (hlt r hr).le]
  · rw [hh]
    change (0 : ℝ) = _
    rw [if_neg (not_le_of_gt (hlt r hr))]

/-- The unsorted genuine marks in radius coordinates, with all already
passed increments carried at the root and all far increments discarded. -/
def pullMarks (F : ℝ → ℝ) (l : Marks) : Marks :=
  l.filterMap fun m => (pullThreshold F |m.1|).map fun q => (q,m.2)

theorem pullMarks_nonneg {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    {l : Marks} {m : ℝ × ℝ} (hm' : m ∈ pullMarks F l) : 0 ≤ m.1 := by
  obtain ⟨v,hv,he⟩ := List.mem_filterMap.1 hm'
  rcases pullThreshold_spec hc hm |v.1| with ⟨r,hr,_,hh⟩ | ⟨hh,_⟩ | ⟨hh,_⟩ <;> rw [hh] at he
  · have he' : (r,v.2) = m := Option.some.inj he
    rw [←he']; exact hr.le
  · have he' : ((0 : ℝ),v.2) = m := Option.some.inj he
    rw [←he']
  · contradiction

theorem pullMarks_sum {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    (l : Marks) {r : ℝ} (hr : 0 < r) :
    ((pullMarks F l).map fun m => if m.1 ≤ r then m.2 else 0).sum =
      (l.map fun m => if |m.1| ≤ F r then m.2 else 0).sum := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have hh := pullThreshold_read hc hm |m.1| m.2 r hr
    unfold pullMarks at ih ⊢
    simp only [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases he : pullThreshold F |m.1| with
    | none =>
      simp only [he,Option.map_none] at hh ⊢
      change (0 : ℝ) = (if |m.1| ≤ F r then m.2 else 0) at hh
      rw [ih,←hh,zero_add]
    | some q =>
      simp only [he,Option.map_some,List.map_cons,List.sum_cons] at hh ⊢
      change (if q ≤ r then m.2 else 0) = _ at hh
      rw [ih,hh]

/-- Sorted radius coordinates of the genuine marks, retaining their
original increments and only the exposed portion of the word. -/
def sortedPullMarks (F : ℝ → ℝ) (l : Marks) : Marks :=
  (pullMarks F l).mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem sortedPullMarks_ordered (F : ℝ → ℝ) (l : Marks) :
    (sortedPullMarks F l).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold sortedPullMarks
  have h := List.pairwise_mergeSort (le := fun (a b : ℝ × ℝ) => decide (a.1 ≤ b.1))
    (fun a b c hab hbc => by simp_all only [decide_eq_true_eq]; exact hab.trans hbc)
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total ..) (pullMarks F l)
  simpa only [decide_eq_true_eq] using h

theorem sortedPullMarks_nonneg {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    {l : Marks} {m : ℝ × ℝ} (hm' : m ∈ sortedPullMarks F l) : 0 ≤ m.1 :=
  pullMarks_nonneg hc hm (List.mem_mergeSort.1 hm')

theorem sortedPullMarks_sum {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    (l : Marks) {r : ℝ} (hr : 0 < r) :
    ((sortedPullMarks F l).map fun m => if m.1 ≤ r then m.2 else 0).sum =
      (l.map fun m => if |m.1| ≤ F r then m.2 else 0).sum := by
  rw [←pullMarks_sum hc hm l hr]
  exact ((List.mergeSort_perm (pullMarks F l) _).map _).sum_eq

end IGBlueprint.Lib.N5_3
