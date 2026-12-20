import IGBlueprint.Lib.N5_3GapFieldLaw
import IGBlueprint.Lib.N5_3PocketChartLaw

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The word with the actual genuine-base readings and an arbitrary constant
opposite weight. This includes the field-only value minus two. -/
theorem pocketWord_reads {c : Curve} {p : Pocket} (hp : p.ofChord c) (w : Word) (b : ℝ) :
    p.readsWord w (pocketWord p w b) b := by
  refine ⟨pocketWord_ordered hp (pocket_atReal_strictMono hp) w b,
    fun r hr => pocketWord_other_cum p w b r hr,?_⟩
  intro x hx
  have hx0 : x ≠ 0 := fun h => by simp [Side.ray,h] at hx
  rw [pocketWord_cum_pos hp (pocket_atReal_strictMono hp) w b (abs_pos.2 hx0)]
  unfold Pocket.read pocketRadius
  have he : p.side.sign*|x| = x := by
    cases hs : p.side with
    | left =>
      have h := N4_5ZI.ray_left hs hx
      simp [hs,Side.sign,abs_of_neg h]
    | right =>
      have h := N4_5ZI.ray_right hs hx
      simp [hs,Side.sign,abs_of_pos h]
  rw [he]

private theorem heights_cum_formula {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    w.heights k x = if x < 0 then -lam k*(1+w.cum .left |x|) else lam k*(1+w.cum .right |x|) := by
  by_cases h : x < 0
  · rw [if_pos h]
    exact heights_left hw k h (fun i he => hx (Or.inr (Or.inl ⟨i,he⟩)))
  · rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]
    exact heights_right hw k (le_of_not_gt h)

/-- The actual unshifted component field is represented by its pulled
genuine marks, with a constant minus-two cumulative on the path bank. -/
theorem pocket_field_law_unshifted {k : ℝ} {c : Curve} {p : Pocket} {w : Word}
    (hw : w.legal) (hp : p.ofChord c) {P : Measure HField} [IsProbabilityMeasure P]
    (hP : PocketFields k w c P) :
    HasLawOn P (p.inPocket k) ((pocketWord p w (-2)).field k) := by
  let u := pocketWord p w (-2)
  have hg := hP.1 p ⟨hp,Or.inr (Or.inl hw)⟩
  have hread := pocketWord_reads hp w (-2)
  have hmark : u.marks ⊆ p.changes w := pocketWord_marks hp hw.1 _
  have hE : EqOn (u.heights k) (p.pocketHeights w k) (p.changes w)ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := fun he => hx (he ▸ mem_insert _ _)
    have hxm : x ∉ u.marks := fun h => hx (hmark h)
    rw [heights_cum_formula hread.1 k hxm]
    unfold Pocket.pocketHeights
    by_cases hxr : x ∈ p.side.ray
    · rw [if_pos hxr]
      have hxm' : p.atReal x ∉ w.marks := fun hh => hx (Or.inr ⟨hxr,hh⟩)
      rw [heights_cum_formula hw.1 k hxm']
      have hxR : p.atReal x ∈ p.side.ray := (N4_5ZE.base_pt hp hxr).2
      have hreadx := hread.2.2 x hxr
      unfold Pocket.read at hreadx
      cases hs : p.side with
      | left =>
        have hx' := N4_5ZI.ray_left hs hxr
        have hy' := N4_5ZI.ray_left hs hxR
        simp only [hs] at hreadx
        rw [if_pos hx',if_pos hy',hreadx]
      | right =>
        have hx' := N4_5ZI.ray_right hs hxr
        have hy' := N4_5ZI.ray_right hs hxR
        simp only [hs] at hreadx
        rw [if_neg hx'.not_gt,if_neg hy'.not_gt,hreadx]
    · rw [if_neg hxr]
      have hother := hread.2.1 |x| (abs_nonneg _)
      cases hs : p.side with
      | left =>
        have hx' : 0 ≤ x := N4_5ZI.not_ray_left hs hxr
        simp only [hs,Side.opp] at hother
        rw [if_neg hx'.not_gt,hother]
        simp [Side.sign]; ring
      | right =>
        have hx' : x ≤ 0 := N4_5ZI.not_ray_right hs hxr
        have hx'' : x < 0 := lt_of_le_of_ne hx' hx0
        simp only [hs,Side.opp] at hother
        rw [if_pos hx'',hother]
        simp [Side.sign]; ring
  have hm := N4_1.mean_spec' k u
  have hm' : InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) (u.mean k) :=
    ⟨hm.1,hm.2.1,fun x hx => by rw [←hE hx]; exact hm.2.2 x (fun hz => hx (hmark hz))⟩
  exact ⟨hg.1.aemeasurable,N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k u) ⟨inferInstance,hg.1,hg.2 _ hm'⟩⟩

/-- Cumulative equality preserves the actual field law for ordered words,
including words carrying the nonlegal bank weight minus two. -/
theorem word_field_eq_of_cum {k : ℝ} {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (he : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r) : w.field k = v.field k := by
  have h : DiffBy k 0 w v := by
    intro x hx
    rw [heights_cum_formula hw k (fun hh => hx (Or.inl hh)),
      heights_cum_formula hv k (fun hh => hx (Or.inr hh)),he _ _ (abs_nonneg _),he _ _ (abs_nonneg _),add_zero]
  have h' := field_shift_of_diffBy h
  simpa only [neg_zero,N25_2Pin.shift_zero,Measure.map_id'] using h'.symm

end IGBlueprint.Lib.N5_3
