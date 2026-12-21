import IGBlueprint.Lib.N14_1PocketShift
import IGBlueprint.Lib.N5_3
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N14_1Cum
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


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

/-- Genuine base charts are strictly increasing, by their positive real
boundary derivative. This holds for finite pockets as well as free shores. -/
theorem pocket_atReal_strictMono {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    StrictMonoOn p.atReal p.side.ray := by
  apply strictMonoOn_of_deriv_pos (N4_5ZE.convex_ray _) (N4_5ZE.continuousOn_hR hp)
  intro r hr
  have hr' := interior_subset hr
  obtain ⟨d,hd,hderiv,-⟩ := N6_6.realDerivatives hp hr' (N4_5ZE.base_pt hp hr').1
  change 0 < deriv p.atReal r
  rwa [hderiv.deriv]

/-- Physical radius corresponding to the positive coordinate along a
pocket's genuine ray. -/
def pocketRadius (p : Pocket) (r : ℝ) : ℝ := |p.atReal (p.side.sign*r)|

theorem pocketRadius_pos {p : Pocket} {c : Curve} (hp : p.ofChord c) {r : ℝ} (hr : 0 < r) :
    0 < pocketRadius p r := by
  have hx : p.side.sign*r ∈ p.side.ray := by
    cases p.side <;> simp_all [Side.sign,Side.ray]
  have h := N14_1.pocket_atReal_mem_ray hp hx
  change 0 < p.side.sign*p.atReal (p.side.sign*r) at h
  unfold pocketRadius
  cases hs : p.side <;> simp only [hs,Side.sign,one_mul,neg_one_mul] at h ⊢
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos h]
    exact h

theorem continuousOn_pocketRadius {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    ContinuousOn (pocketRadius p) (Ioi 0) := by
  unfold pocketRadius
  apply ((continuous_abs.comp_continuousOn (N4_5ZE.continuousOn_hR hp)).comp
    (continuous_const.mul continuous_id).continuousOn)
  intro r hr
  cases p.side <;> simp_all [Side.ray,Side.sign]

theorem strictMonoOn_pocketRadius {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (hm : StrictMonoOn p.atReal p.side.ray) : StrictMonoOn (pocketRadius p) (Ioi 0) := by
  intro r hr q hq hrq
  have hx : p.side.sign*r ∈ p.side.ray := by cases p.side <;> simp_all [Side.sign,Side.ray]
  have hy : p.side.sign*q ∈ p.side.ray := by cases p.side <;> simp_all [Side.sign,Side.ray]
  have hxr := N14_1.pocket_atReal_mem_ray hp hx
  have hyr := N14_1.pocket_atReal_mem_ray hp hy
  unfold pocketRadius
  cases hs : p.side with
  | left =>
    have he := hm hy hx (by simp [hs,Side.sign]; linarith)
    simp only [hs,Side.ray,Side.sign,neg_one_mul,mem_setOf_eq] at hxr hyr he ⊢
    rw [abs_of_neg (by linarith),abs_of_neg (by linarith)]
    linarith
  | right =>
    have he := hm hx hy (by simpa [hs,Side.sign] using hrq)
    simp only [hs,Side.ray,Side.sign,one_mul,mem_setOf_eq] at hxr hyr he ⊢
    rw [abs_of_pos hxr,abs_of_pos hyr]
    exact he

/-- The complete pocket word with the separating cumulative on the holder
flank and all genuine increments read from their physical locations. -/
def pocketWord (p : Pocket) (w : Word) (b : ℝ) : Word :=
  let l := sortedPullMarks (pocketRadius p) (w.atSide p.side)
  p.side.select ⟨l.map (fun m => (-m.1,m.2)),[(0,b)]⟩ ⟨[(0,b)],l⟩

theorem pocketWord_ordered {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (hm : StrictMonoOn p.atReal p.side.ray) (w : Word) (b : ℝ) : (pocketWord p w b).ordered := by
  let l := sortedPullMarks (pocketRadius p) (w.atSide p.side)
  have hl := sortedPullMarks_ordered (pocketRadius p) (w.atSide p.side)
  have hn (m : ℝ × ℝ) (hm' : m ∈ l) : 0 ≤ m.1 :=
    sortedPullMarks_nonneg (continuousOn_pocketRadius hp) (strictMonoOn_pocketRadius hp hm) hm'
  rw [N7_1K.ordered_iff]
  cases hs : p.side with
  | left =>
    have he : l = sortedPullMarks (pocketRadius p) w.left := by simp [l,hs,Word.atSide,Side.select]
    simp only [pocketWord,hs,Side.select,Word.atSide,if_pos rfl,if_true] 
    rw [←he]
    change ((l.map (fun m => (-m.1,m.2))).Pairwise (fun a b => b.1 ≤ a.1) ∧
      ∀ m ∈ l.map (fun m => (-m.1,m.2)), m.1 ≤ 0) ∧
      ([(0,b)] : Marks).Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ m ∈ ([(0,b)] : Marks), 0 ≤ m.1
    refine ⟨⟨List.pairwise_map.2 (hl.imp (fun h => neg_le_neg h)),?_⟩,by simp,by simp⟩
    intro m hm'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hm'
    exact neg_nonpos.2 (hn v hv)
  | right =>
    have he : l = sortedPullMarks (pocketRadius p) w.right := by simp [l,hs,Word.atSide,Side.select]
    simp only [pocketWord,hs,Side.select,Word.atSide,if_neg (by decide : Side.right ≠ Side.left)]
    rw [←he]
    change (([(0,b)] : Marks).Pairwise (fun a b => b.1 ≤ a.1) ∧ ∀ m ∈ ([(0,b)] : Marks), m.1 ≤ 0) ∧
      l.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ m ∈ l, 0 ≤ m.1
    exact ⟨⟨by simp,by simp⟩,hl,hn⟩

theorem pocketWord_other_cum (p : Pocket) (w : Word) (b r : ℝ) (hr : 0 ≤ r) :
    (pocketWord p w b).cum p.side.opp r = b := by
  rw [N14_1.cum_list']
  cases hs : p.side <;> simp [pocketWord,hs,Word.atSide,Side.opp,Side.select,hr]

theorem pocketWord_cum_pos {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (hm : StrictMonoOn p.atReal p.side.ray) (w : Word) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    (pocketWord p w b).cum p.side r = w.cum p.side (pocketRadius p r) := by
  let l := sortedPullMarks (pocketRadius p) (w.atSide p.side)
  have hn (m : ℝ × ℝ) (hm' : m ∈ l) : 0 ≤ m.1 :=
    sortedPullMarks_nonneg (continuousOn_pocketRadius hp) (strictMonoOn_pocketRadius hp hm) hm'
  rw [N14_1.cum_list',N14_1.cum_list']
  have hsum := sortedPullMarks_sum (continuousOn_pocketRadius hp) (strictMonoOn_pocketRadius hp hm) (w.atSide p.side) hr
  change (l.map _).sum = _ at hsum
  rw [←hsum]
  cases hs : p.side with
  | left =>
    have he : l = sortedPullMarks (pocketRadius p) w.left := by simp [l,hs,Word.atSide,Side.select]
    simp only [pocketWord,hs,Side.select,Word.atSide,if_pos rfl,if_true]
    rw [←he]
    change ((l.map (fun m => (-m.1,m.2))).map (fun m => if |m.1| ≤ r then m.2 else 0)).sum = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro m hm'
    simp [Function.comp_def,abs_of_nonneg (hn m hm')]
  | right =>
    have he : l = sortedPullMarks (pocketRadius p) w.right := by simp [l,hs,Word.atSide,Side.select]
    simp only [pocketWord,hs,Word.atSide,Side.select,if_neg (by decide : Side.right ≠ Side.left)]
    rw [←he]
    change (l.map (fun m => if |m.1| ≤ r then m.2 else 0)).sum = _
    congr 1
    apply List.map_congr_left
    intro m hm'
    simp [abs_of_nonneg (hn m hm')]

/-- Every pocket of a legal ordinary holder has a legal second word when
the separator's weight is greater than minus two. -/
theorem pocketWord_legal_reads {p : Pocket} {c : Curve} (hp : p.ofChord c)
    (hm : StrictMonoOn p.atReal p.side.ray) {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b) :
    (pocketWord p w b).legal ∧ p.readsWord w (pocketWord p w b) b := by
  let v := pocketWord p w b
  have hvo := pocketWord_ordered hp hm w b
  have hpos (r : ℝ) (hr : 0 < r) : -2 < v.cum p.side r := by
    rw [show v.cum p.side r = w.cum p.side (pocketRadius p r) from pocketWord_cum_pos hp hm w b hr]
    exact hw.2 _ _ (abs_nonneg _)
  have hzero : -2 < v.cum p.side 0 := by
    obtain ⟨r,he,hr⟩ := ((eventually_cum v p.side 0).and self_mem_nhdsWithin).exists
    rw [←he]
    exact hpos r hr
  refine ⟨⟨hvo,?_⟩,hvo,fun r hr => pocketWord_other_cum p w b r hr,?_⟩
  · intro s r hr
    by_cases hs : s = p.side
    · subst s
      rcases hr.lt_or_eq with h | rfl
      · exact hpos _ h
      · exact hzero
    · have he : s = p.side.opp := by cases hs' : p.side <;> cases s <;> simp_all [Side.opp]
      rw [he,pocketWord_other_cum p w b r hr]
      exact hb
  · intro x hx
    have hx0 : x ≠ 0 := by intro he; simp [Side.ray,he] at hx
    have hr : 0 < |x| := abs_pos.2 hx0
    rw [pocketWord_cum_pos hp hm w b hr]
    unfold Pocket.read pocketRadius
    have he : p.side.sign*|x| = x := by
      cases hs : p.side with
      | left =>
        have h : x < 0 := N4_5ZI.ray_left hs hx
        simp [hs,Side.sign,abs_of_neg h]
      | right =>
        have h : 0 < x := N4_5ZI.ray_right hs hx
        simp [hs,Side.sign,abs_of_pos h]
    rw [he]

/-- A positive new mark is the actual inverse image of an original
mark; only the accumulated reading is newly placed at zero. -/
theorem sortedPullMarks_source {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    {l : Marks} {m : ℝ × ℝ} (hm' : m ∈ sortedPullMarks F l) (hpos : 0 < m.1) :
    ∃ v ∈ l, F m.1 = |v.1| := by
  obtain ⟨v,hv,he⟩ := List.mem_filterMap.1 (List.mem_mergeSort.1 hm')
  rcases pullThreshold_spec hc hm |v.1| with ⟨r,hr,hh,hq⟩ | ⟨hq,_⟩ | ⟨hq,_⟩ <;> rw [hq] at he
  · have h : (r,v.2) = m := Option.some.inj he
    exact ⟨v,hv,by rw [←h]; exact hh⟩
  · have h : ((0 : ℝ),v.2) = m := Option.some.inj he
    rw [←h] at hpos
    exact (lt_irrefl _ hpos).elim
  · contradiction

/-- Every mark of the actual pocket word is a genuine pulled-back mark
or the already registered sided root. -/
theorem pocketWord_marks {p : Pocket} {c : Curve} (hp : p.ofChord c) {w : Word} (hw : w.ordered) (b : ℝ) :
    (pocketWord p w b).marks ⊆ p.changes w := by
  have hm := pocket_atReal_strictMono hp
  let l := sortedPullMarks (pocketRadius p) (w.atSide p.side)
  let v := pocketWord p w b
  have hn (m : ℝ × ℝ) (hm' : m ∈ l) : 0 ≤ m.1 :=
    sortedPullMarks_nonneg (continuousOn_pocketRadius hp) (strictMonoOn_pocketRadius hp hm) hm'
  intro x hx
  by_cases h0 : x = 0
  · subst x; exact mem_insert _ _
  have hmem : ∃ m ∈ l, x = p.side.sign*m.1 := by
    change x ∈ v.marks at hx
    unfold Word.marks InteractingSLE.forceJumpSet at hx
    rcases hx with rfl | (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact (h0 rfl).elim
    · have hm' : ∃ m ∈ v.left, m.1 = x := ⟨v.left.get i,List.get_mem _ _,hi⟩
      cases hs : p.side with
      | left =>
        have he : v.left = l.map (fun m => (-m.1,m.2)) := by simp [v,l,pocketWord,hs,Side.select]
        rw [he] at hm'
        obtain ⟨_,⟨m,hml,rfl⟩,he'⟩ := hm'
        exact ⟨m,hml,by simp [hs,Side.sign,←he']⟩
      | right =>
        have he : v.left = [(0,b)] := by simp [v,pocketWord,hs,Side.select]
        rw [he] at hm'
        obtain ⟨m,hm',he'⟩ := hm'
        simp only [List.mem_singleton] at hm'
        rw [hm'] at he'
        exact (h0 he'.symm).elim
    · have hm' : ∃ m ∈ v.right, m.1 = x := ⟨v.right.get i,List.get_mem _ _,hi⟩
      cases hs : p.side with
      | left =>
        have he : v.right = [(0,b)] := by simp [v,pocketWord,hs,Side.select]
        rw [he] at hm'
        obtain ⟨m,hm',he'⟩ := hm'
        simp only [List.mem_singleton] at hm'
        rw [hm'] at he'
        exact (h0 he'.symm).elim
      | right =>
        have he : v.right = l := by simp [v,l,pocketWord,hs,Side.select]
        rw [he] at hm'
        obtain ⟨m,hml,he'⟩ := hm'
        exact ⟨m,hml,by simp [hs,Side.sign,←he']⟩
  obtain ⟨m,hml,he⟩ := hmem
  have hpos : 0 < m.1 := lt_of_le_of_ne (hn m hml) (fun hh => h0 (by rw [he,←hh,mul_zero]))
  obtain ⟨a,ha,hread⟩ := sortedPullMarks_source (continuousOn_pocketRadius hp) (strictMonoOn_pocketRadius hp hm) hml hpos
  have hxR : x ∈ p.side.ray := by rw [he]; cases p.side <;> simp_all [Side.ray,Side.sign]
  have htar := N14_1.pocket_atReal_mem_ray hp hxR
  have hread' : |p.atReal x| = |a.1| := by simpa [pocketRadius,he] using hread
  refine mem_insert_of_mem _ ⟨hxR,?_⟩
  cases hs : p.side with
  | left =>
    have ha' : a ∈ w.left := by simpa [hs,Word.atSide,Side.select] using ha
    have hn := N14_1.left_nonpos hw ha'
    have ht := N4_5ZI.ray_left hs htar
    have heq : p.atReal x = a.1 := by rw [abs_of_neg ht,abs_of_nonpos hn] at hread'; linarith
    rw [heq]
    obtain ⟨i,hi⟩ := List.mem_iff_get.1 ha'
    exact hi ▸ (show w.xL i ∈ w.marks from Or.inr (Or.inl ⟨i,rfl⟩))
  | right =>
    have ha' : a ∈ w.right := by simpa [hs,Word.atSide,Side.select] using ha
    have hn := N14_1.right_nonneg hw ha'
    have ht := N4_5ZI.ray_right hs htar
    have heq : p.atReal x = a.1 := by rwa [abs_of_pos ht,abs_of_nonneg hn] at hread'
    rw [heq]
    obtain ⟨i,hi⟩ := List.mem_iff_get.1 ha'
    exact hi ▸ (show w.xR i ∈ w.marks from Or.inr (Or.inr ⟨i,rfl⟩))

end IGBlueprint.Lib.N5_3
