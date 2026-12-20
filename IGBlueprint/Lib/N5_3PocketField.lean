import IGBlueprint.Lib.N5_3PocketWordAssemble
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

/-- Adding a real constant commutes with the actual conformal pocket field. -/
theorem pocket_read_shift {c : Curve} {p : Pocket} (hp : p.ofChord c) (k d : ℝ) (h : HField) :
    p.inPocket k (shift h d) = shift (p.inPocket k h) d := by
  obtain ⟨hd,hm,hi,_,ha⟩ := N4_5J.pocket_facts hp
  have hb : ContinuousOn (fun z => -chi k*p.arg z) (points hWin) :=
    ha.const_mul _
  have he := PlaneTurn.pullAdd_shift (U := hWin) (V := hWin) hd hi hm hb d 0
    (g' := fun z => -chi k*p.arg z) (fun _ _ => (sub_zero _).symm) h
  simpa only [N4_5J.inPocket_eq,sub_zero] using he

/-- Prepending the two outside forces at the common root preserves the
registered finite jump set, which already includes zero. -/
private theorem marks_more_eq (w : Word) (a b : ℝ) : (w.more a b).marks = w.marks := by
  have hl : range (w.more a b).xL = insert 0 (range w.xL) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨j,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨⟨0,by change 0 < w.left.length+1; omega⟩,rfl⟩
      · exact ⟨i.succ,rfl⟩
  have hr : range (w.more a b).xR = insert 0 (range w.xR) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨j,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨⟨0,by change 0 < w.right.length+1; omega⟩,rfl⟩
      · exact ⟨i.succ,rfl⟩
  unfold Word.marks InteractingSLE.forceJumpSet
  rw [hl,hr]
  ext x
  simp only [mem_insert_iff,mem_union]
  tauto

/-- A real shift transports a GFF with its boundary data. The centered
zero-boundary field is exactly unchanged. -/
private theorem gff_boundary_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → HField} {b : ℝ → ℝ} {S : Set ℝ} (h : InteractingSLE.IsGFFWithBoundaryData P H b S)
    (d : ℝ) :
    InteractingSLE.IsGFFWithBoundaryData P (fun ω => shift (H ω) d) (fun x => b x+d) S := by
  have hs : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  refine ⟨hs.comp h.1,fun m hm => ?_⟩
  let m₀ := fun z => m z-d
  have hm₀ : InteractingSLE.IsBoundedHarmonicExtension b S m₀ := by
    obtain ⟨hh,⟨C,hC⟩,hl⟩ := hm
    exact ⟨fun z hz => (hh z hz).sub (InnerProductSpace.harmonicAt_const _),
      ⟨C+|d|,fun z hz => (abs_sub _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => by simpa only [add_sub_cancel_right] using (hl x hx).sub_const d⟩
  have he : (fun (φ : HTest) ω => shift (H ω) d φ-∫ z, m z*φ z) =
      fun φ ω => H ω φ-∫ z, m₀ z*φ z := by
    funext φ ω
    have hi : Integrable (fun z => m z*φ z) := N25_2.integrable_mul_test hm.1.continuousOn φ
    have hd : Integrable (fun z => d*φ z) := N25_2.integrable_mul_test continuousOn_const φ
    have heq : (fun z => m₀ z*φ z) = fun z => m z*φ z-d*φ z := funext fun z => by dsimp [m₀]; ring
    rw [N25_2Pin.shift_apply,heq,integral_sub hi hd,integral_const_mul,mass]
    ring
  rw [he]
  exact h.2 _ hm₀

private theorem fieldGraph_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    FieldGraph k w (graphPath k w) := Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk hw)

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
  have hm := N4_1.mean_spec' k v
  have hm' : InteractingSLE.IsBoundedHarmonicExtension b S (v.mean k) := by
    refine ⟨hm.1,hm.2.1,fun x hx => ?_⟩
    rw [← hb hx]
    exact hm.2.2 x (fun hx' => hx (hS hx'))
  exact N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k v) ⟨inferInstance,hG.1,hG.2 _ hm'⟩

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
    marks_more_eq w _ _,?_⟩
  intro x
  have hlam := lam_pos hk
  change (w.more (d/lam k) (-(d/lam k))).heights k x = _
  rw [N14_1.heights_more]
  split_ifs <;> field_simp [hlam.ne'] <;> ring

/-- The shifted conditional field data, on every genuine component, is
that of the legal second word read in the actual pocket chart. The same
formula covers the two orders by choosing the appropriate signed shift. -/
theorem shifted_pocket_fieldLaw_fixed {k d b : ℝ} (hk : 0 < k) {w v : Word} (hw : w.legal) (hv : v.legal)
    (h : DiffBy k d w v) {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hb : -2 < b) (hsep : p.side.sign*lam k-d = -p.side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    let u := pocketWord p (w.more (d/lam k) (-(d/lam k))) b
    u.legal ∧ p.readsWord v u b ∧ HasLawOn P (fun H => p.inPocket k (shift H (-d))) (u.field k) := by
  let u₀ := w.more (d/lam k) (-(d/lam k))
  obtain ⟨hu₀,hcum,hmarks,hheight⟩ := shifted_word_cum hk hw.1 hv h
  intro u
  have hm := pocket_atReal_strictMono hp
  obtain ⟨hu,hread⟩ := pocketWord_legal_reads hp hm hu₀ hb
  have hread' : p.readsWord v u b := by
    refine ⟨hread.1,hread.2.1,?_⟩
    intro x hx
    rw [hread.2.2 x hx,Pocket.read,Pocket.read,hcum _ _ (abs_nonneg _)]
  have hshift := gff_boundary_shift (hP.1 p ⟨hp,Or.inr (Or.inl hw)⟩) (-d)
  have he : (fun H => p.inPocket k (shift H (-d))) = fun H => shift (p.inPocket k H) (-d) :=
    funext fun H => pocket_read_shift hp k _ H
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
    change _ = (if x ∈ p.side.ray then w.heights k (p.atReal x) else p.side.sign*lam k)-d
    by_cases hxr : x ∈ p.side.ray
    · rw [if_pos hxr]
      have hxm' : p.atReal x ∉ w.marks := fun hh => hx (Or.inr ⟨hxr,hh⟩)
      have hxm'' : p.atReal x ∉ u₀.marks := by rwa [hmarks]
      rw [←hheight _,heights_of_unmarked_cum hu₀.1 k hxm'']
      have hxR := (show p.atReal x ∈ p.side.ray from (N4_5ZE.base_pt hp hxr).2)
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
  refine ⟨hu,hread',hG.1.aemeasurable,?_⟩
  exact map_eq_word_field_of_boundary hG k u huMarks hbu

theorem shifted_pocket_fieldLaw {k d b : ℝ} (hk : 0 < k) {w v : Word} (hw : w.legal) (hv : v.legal)
    (h : DiffBy k d w v) {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hb : -2 < b) (hsep : p.side.sign*lam k-d = -p.side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    ∃ u : Word, u.legal ∧ p.readsWord v u b ∧ HasLawOn P (fun H => p.inPocket k (shift H (-d))) (u.field k) := by
  exact ⟨_,shifted_pocket_fieldLaw_fixed hk hw hv h hp hb hsep hP⟩

/-- Shifting by the fixed height difference preserves independence of all
finite families of conditional component fields. -/
theorem shifted_pocket_across {k d : ℝ} {w : Word} (hw : w.legal) {c : Curve}
    {P : Measure HField} (hP : PocketFields k w c P) (s : Side) :
    Across P (fun p => p.ofChord c ∧ p.side = s) (fun p H => p.inPocket k (shift H (-d))) := by
  intro n p hp hinj
  have h := hP.2 n p (fun i => ⟨(hp i).1,Or.inr (Or.inl hw)⟩) hinj
  have hm : Measurable (fun H : HField => shift H (-d)) := N25_2.measurable_add_fld _
  refine (h.comp (fun _ H => shift H (-d)) (fun _ => hm)).congr ?_
  intro i
  exact ae_of_all _ fun H => (pocket_read_shift (hp i).1 k (-d) H).symm

/-- **A graph path of a field with the field law is a path of the word.** -/
theorem pathOf_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} (hh : HasLawOn P h (w.field k)) :
    PathOf k w P h (fun ω => graphPath k w (h ω)) := by
  obtain ⟨hGm, hG⟩ := fieldGraph_graphPath hk hw
  set Φ : HField → Curve × HField := fun g => (graphPath k w g, g) with hΦ
  have hΦm : Measurable Φ := hGm.prodMk measurable_id
  refine ⟨hΦm.comp_aemeasurable hh.1, ?_⟩
  show P.map (Φ ∘ h) = paired k w
  rw [← AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hh.1, hh.2,
    ← N4_1.paired_snd' hk hw, Measure.map_map hΦm measurable_snd]
  conv_rhs => rw [← Measure.map_id (μ := paired k w)]
  refine Measure.map_congr ?_
  filter_upwards [hG] with p hp
  show (graphPath k w p.2, p.2) = p
  rw [hp]

/-- The actual conditional field in one component recovers a chordal
path reading the prescribed second word. -/
theorem shifted_pocket_graph {k d b : ℝ} (hk : 0 < k) {w v : Word} (hw : w.legal) (hv : v.legal)
    (h : DiffBy k d w v) {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hb : -2 < b) (hsep : p.side.sign*lam k-d = -p.side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    ∃ u : Word, u.legal ∧ p.readsWord v u b ∧
      PathOf k u P (fun H => p.inPocket k (shift H (-d))) (fun H => graphPath k u (p.inPocket k (shift H (-d)))) ∧
      Recovers P (fun H => p.inPocket k (shift H (-d))) (fun H => graphPath k u (p.inPocket k (shift H (-d)))) := by
  obtain ⟨u,hu,hread,hfield⟩ := shifted_pocket_fieldLaw hk hw hv h hp hb hsep hP
  exact ⟨u,hu,hread,pathOf_graphPath hk hu.1 hfield,hfield.1,graphPath k u,
    (fieldGraph_graphPath hk hu.1).1,ae_of_all _ fun _ => rfl⟩

end IGBlueprint.Lib.N5_3
