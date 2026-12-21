import IGBlueprint.Lib.N5_3GeneralPocketWord
import IGBlueprint.Lib.N14_1PocketShift
import IGBlueprint.Lib.N5_3
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N14_1PocketGFF
import IGBlueprint.Lib.N37_3Opening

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
        obtain ⟨z,hz,he'⟩ := hm'
        obtain ⟨m,hml,rfl⟩ := List.mem_map.1 hz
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

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

private theorem heights_of_unmarked_cum {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    w.heights k x = if x < 0 then -lam k*(1+w.cum .left |x|)
      else lam k*(1+w.cum .right |x|) := by
  by_cases h : x < 0
  · rw [if_pos h]
    exact heights_left hw k h (fun i he => hx (Or.inr (Or.inl ⟨i,he⟩)))
  · rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]
    exact heights_right hw k (le_of_not_gt h)

private theorem map_eq_word_field_of_boundary {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → HField} {b : ℝ → ℝ} {S : Set ℝ}
    (hG : InteractingSLE.IsGFFWithBoundaryData P H b S) (k : ℝ) (v : Word)
    (hS : v.marks ⊆ S) (hb : EqOn (v.heights k) b Sᶜ) :
    P.map H = v.field k := by
  have hm := N37_3.mean_spec k v
  have hm' : InteractingSLE.IsBoundedHarmonicExtension b S (v.mean k) := by
    refine ⟨hm.1,hm.2.1,fun x hx => ?_⟩
    rw [← hb hx]
    exact hm.2.2 x (fun hx' => hx (hS hx'))
  exact N37_3.map_eq_gffLaw (N37_3.locInt_mean k v) ⟨inferInstance,hG.1,hG.2 _ hm'⟩

/-- The target word can be represented using the holder's original marks
and two added root increments. This keeps the genuine change set under
control even when the given target word has extra passive marks. -/
theorem shifted_word_cum {k d : ℝ} (hk : 0 < k) {w v : Word}
    (hw : w.ordered) (hv : v.legal) (h : DiffBy k d w v) :
    let u := w.more (d/lam k) (-(d/lam k))
    u.legal ∧ (∀ s r, 0 ≤ r → u.cum s r = v.cum s r) ∧ u.marks = w.marks ∧
      (∀ x, u.heights k x = w.heights k x-d) := by
  intro u
  have hc (s : Side) (r : ℝ) (hr : 0 ≤ r) : u.cum s r = v.cum s r := by
    rw [N14_1.cum_more' _ _ _ _ hr]
    obtain ⟨hR,hL⟩ := cum_of_diffBy hk hw hv.1 h hr
    cases s <;> simp [Side.select,hR,hL] <;> ring
  refine ⟨⟨N14_1.ordered_more' hw _ _,fun s r hr => by rw [hc s r hr]; exact hv.2 s r hr⟩,hc,
    N14_1.marks_more_eq w _ _,?_⟩
  intro x
  have hlam := lam_pos hk
  change (w.more (d/lam k) (-(d/lam k))).heights k x = _
  rw [N14_1.heights_more]
  split_ifs <;> field_simp [hlam.ne'] <;> ring

/-- The shifted conditional field data, on every genuine component, is
that of the legal second word read in the actual pocket chart. The same
formula covers the two orders by choosing the appropriate signed shift. -/
theorem shifted_pocket_fieldLaw {k d b : ℝ} (hk : 0 < k) {w v : Word} (hw : w.legal) (hv : v.legal)
    (h : DiffBy k d w v) {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hb : -2 < b) (hsep : p.side.sign*lam k-d = -p.side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    ∃ u : Word, u.legal ∧ p.readsWord v u b ∧ HasLawOn P (fun H => p.inPocket k (shift H (-d))) (u.field k) := by
  let u₀ := w.more (d/lam k) (-(d/lam k))
  obtain ⟨hu₀,hcum,hmarks,hheight⟩ := shifted_word_cum hk hw.1 hv h
  let u := pocketWord p u₀ b
  have hm := pocket_atReal_strictMono hp
  obtain ⟨hu,hread⟩ := pocketWord_legal_reads hp hm hu₀ hb
  have hread' : p.readsWord v u b := by
    refine ⟨hread.1,hread.2.1,?_⟩
    intro x hx
    rw [hread.2.2 x hx,Pocket.read,Pocket.read,hcum _ _ (abs_nonneg _)]
  have hshift := N14_1.gff_boundary_shift (hP.1 p ⟨hp,Or.inr (Or.inl hw)⟩) (-d)
  have he : (fun H => p.inPocket k (shift H (-d))) = fun H => shift (p.inPocket k H) (-d) :=
    funext fun H => N14_1.inPocket_shift hp k _ H
  have hG : InteractingSLE.IsGFFWithBoundaryData P (fun H => p.inPocket k (shift H (-d)))
      (fun x => p.pocketHeights w k x-d) (p.changes w) := by
    rw [he]
    simpa only [sub_eq_add_neg] using hshift
  have huMarks : u.marks ⊆ p.changes w := by
    have hh := pocketWord_marks hp hu₀.1 b
    unfold Pocket.changes at hh ⊢
    rw [hmarks] at hh
    exact hh
  have hbu : EqOn (u.heights k) (fun x => p.pocketHeights w k x-d) (p.changes w)ᶜ := by
    intro x hx
    have hx0 : x ≠ 0 := fun he => hx (he ▸ mem_insert _ _)
    have hxm : x ∉ u.marks := fun hh => hx (huMarks hh)
    rw [heights_of_unmarked_cum hu.1 k hxm]
    unfold Pocket.pocketHeights
    by_cases hxr : x ∈ p.side.ray
    · rw [if_pos hxr]
      have hxm' : p.atReal x ∉ w.marks := fun hh => hx (Or.inr ⟨hxr,hh⟩)
      have hxm'' : p.atReal x ∉ u₀.marks := by rwa [hmarks]
      rw [←hheight _,heights_of_unmarked_cum hu₀.1 k hxm'']
      have hxR := N14_1.pocket_atReal_mem_ray hp hxr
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
        simp only [hs,Side.opp,Side.sign,neg_one_mul] at hother hsep ⊢
        rw [if_neg hx'.not_gt,hother]
        linarith
      | right =>
        have hx' : x ≤ 0 := N4_5ZI.not_ray_right hs hxr
        have hx'' : x < 0 := lt_of_le_of_ne hx' hx0
        simp only [hs,Side.opp,Side.sign,one_mul,neg_mul] at hother hsep ⊢
        rw [if_pos hx'',hother]
        linarith
  refine ⟨u,hu,hread',hG.1.aemeasurable,?_⟩
  exact map_eq_word_field_of_boundary hG k u huMarks hbu

end IGBlueprint.Lib.N5_3