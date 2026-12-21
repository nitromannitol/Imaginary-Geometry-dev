import IGBlueprint.Lib.N5_3GeneralPocketWord
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

/-- The supremum of rational coordinates strictly preceding a physical
mark, zero if there are none and infinity if all precede it. -/
def thresholdSup (F : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : ℚ, if 0 < (r : ℝ) ∧ F r < x then ENNReal.ofReal r else 0

theorem measurable_thresholdSup {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hF : ∀ r, Measurable fun ω => F ω r) (x : ℝ) :
    Measurable fun ω => thresholdSup (F ω) x := by
  unfold thresholdSup
  refine Measurable.iSup fun r => ?_
  by_cases hr : 0 < (r : ℝ)
  · simp only [hr,true_and]
    exact Measurable.ite (measurableSet_lt (hF r) measurable_const) measurable_const measurable_const
  · simp [hr]

theorem thresholdSup_exact {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) (mF : StrictMonoOn F (Ioi 0))
    (x : ℝ) :
    (if thresholdSup F x = ⊤ then none else some (thresholdSup F x).toReal) = pullThreshold F x := by
  rcases pullThreshold_spec hF mF x with ⟨r,hr,he,hq⟩ | ⟨hq,ht⟩ | ⟨hq,ht⟩
  · have hsup : thresholdSup F x = ENNReal.ofReal r := by
      refine le_antisymm (iSup_le fun t => ?_) ?_
      split_ifs with ht
      · rw [←he] at ht
        exact ENNReal.ofReal_le_ofReal ((mF.lt_iff_lt ht.1 hr).1 ht.2).le
      · exact zero_le
      by_contra! hlt
      have hfin : thresholdSup F x ≠ ⊤ := ne_top_of_lt hlt
      have hr' : (thresholdSup F x).toReal < r := by
        have h := ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top |>.2 hlt
        rwa [ENNReal.toReal_ofReal hr.le] at h
      obtain ⟨t,ht₁,ht₂⟩ := exists_rat_btwn hr'
      have ht0 : 0 < (t : ℝ) := ENNReal.toReal_nonneg.trans_lt ht₁
      have ht' : F t < x := he ▸ mF ht0 hr ht₂
      have hu : ENNReal.ofReal t ≤ thresholdSup F x := by
        exact (le_iSup (fun r : ℚ => if 0 < (r : ℝ) ∧ F r < x then ENNReal.ofReal r else 0) t).trans_eq' (by rw [if_pos ⟨ht0,ht'⟩])
      have h := ENNReal.toReal_mono hfin hu
      rw [ENNReal.toReal_ofReal ht0.le] at h
      exact ht₁.not_ge h
    rw [hsup,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr.le,hq]
  · have hsup : thresholdSup F x = 0 := by
      refine le_antisymm (iSup_le fun t => ?_) (zero_le)
      rw [if_neg (fun h => (ht t h.1).not_gt h.2)]
    rw [hsup,if_neg (by simp),ENNReal.toReal_zero,hq]
  · have hsup : thresholdSup F x = ⊤ := by
      by_contra hfin
      obtain ⟨t,h⟩ := exists_rat_gt (thresholdSup F x).toReal
      have ht0 : 0 < (t : ℝ) := ENNReal.toReal_nonneg.trans_lt h
      have hu : ENNReal.ofReal t ≤ thresholdSup F x := by
        exact (le_iSup (fun r : ℚ => if 0 < (r : ℝ) ∧ F r < x then ENNReal.ofReal r else 0) t).trans_eq' (by rw [if_pos ⟨ht0,ht _ ht0⟩])
      have h' := ENNReal.toReal_mono hfin hu
      rw [ENNReal.toReal_ofReal ht0.le] at h'
      exact h.not_ge h'
    rw [hsup,if_pos rfl,hq]

private theorem measurable_some_mark : Measurable (some : (ℝ × ℝ) → Option (ℝ × ℝ)) := by
  apply measurable_generateFrom
  intro s hs
  rcases hs with rfl | ⟨A,hA,rfl⟩
  · have he : (some : (ℝ × ℝ) → Option (ℝ × ℝ)) ⁻¹' {none} = ∅ := by ext x; simp
    rw [he]; exact MeasurableSet.empty
  · have he : (some : (ℝ × ℝ) → Option (ℝ × ℝ)) ⁻¹' (some '' A) = A := by ext x; simp
    rwa [he]

private theorem measurable_cons_mark : Measurable (fun p : (ℝ × ℝ) × Marks => p.1::p.2) := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun n => ?_)
  cases n with
  | zero => exact measurable_some_mark.comp measurable_fst
  | succ n => exact (measurable_pi_apply n).comp ((comap_measurable fun l : Marks => fun j : ℕ => l[j]?).comp measurable_snd)

/-- Borel candidate list in outward radial order, with a signed coordinate
conversion applied to every retained threshold. -/
def readMarks (F : ℝ → ℝ) (a : ℝ) : Marks → Marks
  | [] => []
  | m::l => if thresholdSup F |m.1| = ⊤ then readMarks F a l
      else (a*(thresholdSup F |m.1|).toReal,m.2)::readMarks F a l

theorem measurable_readMarks {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hF : ∀ r, Measurable fun ω => F ω r) (a : ℝ) (l : Marks) :
    Measurable fun ω => readMarks (F ω) a l := by
  induction l with
  | nil => exact measurable_const
  | cons m l ih =>
    have hm := measurable_thresholdSup hF |m.1|
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const) ih
      (measurable_cons_mark.comp ((hm.ennreal_toReal.const_mul a |>.prodMk measurable_const).prodMk ih))

theorem readMarks_eq_pullMarks {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) (mF : StrictMonoOn F (Ioi 0))
    (a : ℝ) (l : Marks) :
    readMarks F a l = (pullMarks F l).map (fun m => (a*m.1,m.2)) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    have he := thresholdSup_exact hF mF |m.1|
    rw [readMarks]
    unfold pullMarks
    simp only [List.filterMap_cons]
    rw [←he]
    by_cases H : thresholdSup F |m.1| = ⊤
    · rw [if_pos H,if_pos H]
      exact ih
    · rw [if_neg H,if_neg H]
      simp only [Option.map_some,List.map_cons]
      rw [ih]
      rfl

theorem pullThreshold_monotone {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) (mF : StrictMonoOn F (Ioi 0))
    {x y r s : ℝ} (hxy : x ≤ y) (hr : pullThreshold F x = some r) (hs : pullThreshold F y = some s) :
    r ≤ s := by
  rcases pullThreshold_spec hF mF x with ⟨r',hr',he,he'⟩ | ⟨he',he⟩ | ⟨he',he⟩ <;> rw [hr] at he'
  · have er := Option.some.inj he'
    rcases pullThreshold_spec hF mF y with ⟨s',hs',hf,hf'⟩ | ⟨hf',hf⟩ | ⟨hf',hf⟩ <;> rw [hs] at hf'
    · have es := Option.some.inj hf'
      rw [er,es]
      exact (mF.le_iff_le hr' hs').1 (by rwa [he,hf])
    · exact ((hf r' hr').not_ge (he ▸ hxy)).elim
    · contradiction
  · have er := Option.some.inj he'
    rw [er]
    rcases pullThreshold_spec hF mF y with ⟨s',hs',hf,hf'⟩ | ⟨hf',hf⟩ | ⟨hf',hf⟩ <;> rw [hs] at hf'
    · rw [Option.some.inj hf']; exact hs'.le
    · rw [Option.some.inj hf']
    · contradiction
  · contradiction

theorem pullMarks_ordered_of_ordered {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) (mF : StrictMonoOn F (Ioi 0))
    {l : Marks} (hl : l.Pairwise (fun m n => |m.1| ≤ |n.1|)) :
    (pullMarks F l).Pairwise (fun m n => m.1 ≤ n.1) := by
  unfold pullMarks
  refine hl.filterMap _ ?_
  intro m n hmn a ha b hb
  cases hm : pullThreshold F |m.1| <;> cases hn : pullThreshold F |n.1| <;> simp [hm,hn] at ha hb
  case some.some r s =>
    rw [←ha,←hb]
    exact pullThreshold_monotone hF mF hmn hm hn

theorem sortedPullMarks_eq_ordered {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) (mF : StrictMonoOn F (Ioi 0))
    {l : Marks} (hl : l.Pairwise (fun m n => |m.1| ≤ |n.1|)) :
    sortedPullMarks F l = pullMarks F l := by
  unfold sortedPullMarks
  apply List.mergeSort_of_pairwise
  simpa only [decide_eq_true_eq] using pullMarks_ordered_of_ordered hF mF hl

end IGBlueprint.Lib.N5_3
