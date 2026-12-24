import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N8_2DropZeroArc
import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N42_1WordReads

/-!
# Node 78.1: words without idle marks

`exists_tight`: an ordered word has the cumulatives of a word without idle marks. `word_ext`: such a word is determined by its cumulatives.
`net`, `sum_net`, `exists_merge`, `list_ext` and `ordered_iff` are taken over from `S2_N11_4StageChart`, `N11_4SqaWrd` and `N11_4SqdWrd` (node 11.4),
so that node 78.1 does not import files of node 11.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.Lib

/-! ### Sums over positions -/

def net (l : Marks) (p : ℝ) : ℝ := ((l.filter fun m => m.1 = p).map Prod.snd).sum

theorem net_cons (a : ℝ × ℝ) (l : Marks) (p : ℝ) : net (a :: l) p = (if a.1 = p then a.2 else 0) + net l p := by
  unfold net
  by_cases h : a.1 = p
  · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ite_eq_left h]
  · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, zero_add]

theorem net_zero {l : Marks} {p : ℝ} (h : p ∉ (l.map Prod.fst).toFinset) : net l p = 0 := by
  unfold net
  rw [List.filter_eq_nil_iff.2 fun m hm e => h (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, of_decide_eq_true e⟩))]
  rfl

theorem sum_net (F : ℝ → ℝ) (l : Marks) : (l.map fun m => F m.1 * m.2).sum = ∑ p ∈ (l.map Prod.fst).toFinset, F p * net l p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsub : (l.map Prod.fst).toFinset ⊆ ((a :: l).map Prod.fst).toFinset := by
      rw [List.map_cons, List.toFinset_cons]
      exact Finset.subset_insert _ _
    have ha : a.1 ∈ ((a :: l).map Prod.fst).toFinset := by simp
    have h1 : ∑ p ∈ ((a :: l).map Prod.fst).toFinset, F p * net l p = ∑ p ∈ (l.map Prod.fst).toFinset, F p * net l p :=
      (Finset.sum_subset hsub fun p _ hp => by rw [net_zero hp, mul_zero]).symm
    simp only [net_cons, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left ha, h1, ← ih, List.map_cons, List.sum_cons]

theorem sg_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem sg_back (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sg_sq, one_mul]

theorem sg_inj {s : Side} {x y : ℝ} (h : s.sign * x = s.sign * y) : x = y := by rw [← sg_back s x, h, sg_back]

/-- The marks at one position are put together, in the order of the side, and marks of no weight are dropped. -/
theorem exists_merge (s : Side) (l : Marks) : ∃ l' : Marks, l'.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) ∧
    (∀ a ∈ l', a.2 ≠ 0 ∧ ∃ m ∈ l, m.1 = a.1) ∧
    ∀ F : ℝ → ℝ, (l'.map fun m => F m.1 * m.2).sum = (l.map fun m => F m.1 * m.2).sum := by
  let T : Finset ℝ := (l.map Prod.fst).toFinset.filter fun p => net l p ≠ 0
  let U : Finset ℝ := T.image fun p => s.sign * p
  have hinj : ∀ x ∈ T, ∀ y ∈ T, s.sign * x = s.sign * y → x = y := fun x _ y _ e => sg_inj e
  refine ⟨(U.sort (· ≤ ·)).map fun q => (s.sign * q, net l (s.sign * q)), ?_, ?_, ?_⟩
  · refine List.pairwise_map.2 ((Finset.sortedLT_sort U).pairwise.imp fun {a b} h => ?_)
    show s.sign * (s.sign * a) < s.sign * (s.sign * b)
    rwa [sg_back, sg_back]
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 hq)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
    refine ⟨?_, m, hm, ?_⟩
    · show net l (s.sign * (s.sign * p)) ≠ 0
      rwa [sg_back]
    · show m.1 = s.sign * (s.sign * p)
      rw [sg_back, e]
  · intro F
    rw [sum_net F l, List.map_map]
    have e1 : ∀ G : ℝ → ℝ, ((U.sort (· ≤ ·)).map G).sum = ∑ q ∈ U, G q := fun G => by
      rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq U (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]
    rw [e1, Finset.sum_image hinj]
    have e2 : ∀ p ∈ T, ((fun m : ℝ × ℝ => F m.1 * m.2) ∘ fun q => (s.sign * q, net l (s.sign * q))) (s.sign * p) = F p * net l p := fun p _ => by
      simp only [Function.comp, sg_back]
    rw [Finset.sum_congr rfl e2]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_
    have : net l p = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.2 ⟨hp, h⟩)
    rw [this, mul_zero]

/-! ### Order -/

theorem ordered_iff (w : Word) : w.ordered ↔
    ∀ s, (w.atSide s).Pairwise (fun a b => s.sign * a.1 ≤ s.sign * b.1) ∧ ∀ a ∈ w.atSide s, 0 ≤ s.sign * a.1 := by
  constructor
  · rintro h s
    refine ⟨?_, N7_3Fin.signs h s⟩
    obtain ⟨h1, -, h3, -⟩ := h
    cases s
    · refine List.pairwise_iff_get.2 fun i j hij => ?_
      have : (w.left.get j).1 ≤ (w.left.get i).1 := h1 hij.le
      show (-1 : ℝ) * (w.left.get i).1 ≤ -1 * (w.left.get j).1
      linarith
    · refine List.pairwise_iff_get.2 fun i j hij => ?_
      have : (w.right.get i).1 ≤ (w.right.get j).1 := h3 hij.le
      show (1 : ℝ) * (w.right.get i).1 ≤ 1 * (w.right.get j).1
      linarith
  · intro H
    have L := H .left
    have R := H .right
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rcases hij.lt_or_eq with hlt | rfl
      · have : (-1 : ℝ) * (w.left.get i).1 ≤ -1 * (w.left.get j).1 := List.pairwise_iff_get.1 L.1 i j hlt
        show (w.left.get j).1 ≤ (w.left.get i).1
        linarith
      · exact le_rfl
    · have : (0 : ℝ) ≤ -1 * (w.left.get i).1 := L.2 _ (List.get_mem _ _)
      show (w.left.get i).1 ≤ 0
      linarith
    · rcases hij.lt_or_eq with hlt | rfl
      · have : (1 : ℝ) * (w.right.get i).1 ≤ 1 * (w.right.get j).1 := List.pairwise_iff_get.1 R.1 i j hlt
        show (w.right.get i).1 ≤ (w.right.get j).1
        linarith
      · exact le_rfl
    · have : (0 : ℝ) ≤ 1 * (w.right.get i).1 := R.2 _ (List.get_mem _ _)
      show 0 ≤ (w.right.get i).1
      linarith

/-! ### Tight words -/

/-- No idle marks, with the order. -/
def Tgt (w : Word) : Prop := ∀ s, (w.atSide s).Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) ∧ ∀ a ∈ w.atSide s, a.2 ≠ 0 ∧ 0 ≤ s.sign * a.1

theorem Tgt.ordered {w : Word} (h : Tgt w) : w.ordered :=
  (ordered_iff w).2 fun s => ⟨(h s).1.imp fun h => h.le, fun a ha => ((h s).2 a ha).2⟩

theorem tight_iff {w : Word} : w.ordered ∧ TightWord w ↔ Tgt w := by
  have nd : ∀ (s : Side) (l : Marks), l.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) → (l.map Prod.fst).Nodup := fun s l h =>
    List.pairwise_map.2 (h.imp fun {a b} h e => by rw [e] at h; exact lt_irrefl _ h)
  constructor
  · rintro ⟨ho, h1, h2, h3⟩ s
    obtain ⟨k1, k2⟩ := (ordered_iff w).1 ho s
    have hn : ((w.atSide s).map Prod.fst).Nodup := by cases s; exacts [h2, h3]
    have hz : ∀ a ∈ w.atSide s, a.2 ≠ 0 := fun a ha => h1 a (List.mem_append.2 (by cases s; exacts [Or.inl ha, Or.inr ha]))
    refine ⟨((List.pairwise_map.1 hn).and k1).imp fun {a b} h => lt_of_le_of_ne h.2 fun e => h.1 (sg_inj e), fun a ha => ⟨hz a ha, k2 a ha⟩⟩
  · intro h
    refine ⟨h.ordered, fun m hm => ?_, nd .left _ (h .left).1, nd .right _ (h .right).1⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact ((h .left).2 m hm).1
    · exact ((h .right).2 m hm).1

/-- **Idle marks can be removed.** -/
theorem exists_tight {w : Word} (hw : w.ordered) : ∃ w' : Word, Tgt w' ∧ ∀ s r, w'.cum s r = w.cum s r := by
  choose l h1 h2 h3 using fun s => exists_merge s (w.atSide s)
  let w' : Word := ⟨l .left, l .right⟩
  have e : ∀ s, w'.atSide s = l s := fun s => by cases s <;> rfl
  have ht : Tgt w' := fun s => by
    rw [e]
    refine ⟨h1 s, fun a ha => ⟨(h2 s a ha).1, ?_⟩⟩
    obtain ⟨m, hm, em⟩ := (h2 s a ha).2
    rw [← em]; exact N7_3Fin.signs hw s m hm
  refine ⟨w', ht, fun s r => ?_⟩
  rw [N7_3Fin.cum_eq ht.ordered, N7_3Fin.cum_eq hw, e]
  have := h3 s fun x => if s.sign * x ≤ r then 1 else 0
  simpa only [ite_mul, one_mul, zero_mul] using this

/-- The sum of the weights up to `r`. -/
def upTo (s : Side) (l : Marks) (r : ℝ) : ℝ := (l.map fun m => if s.sign * m.1 ≤ r then m.2 else 0).sum

theorem upTo_cons (s : Side) (a : ℝ × ℝ) (l : Marks) (r : ℝ) : upTo s (a :: l) r = (if s.sign * a.1 ≤ r then a.2 else 0) + upTo s l r := by
  simp [upTo]

theorem upTo_zero {s : Side} {l : Marks} {r : ℝ} (h : ∀ b ∈ l, r < s.sign * b.1) : upTo s l r = 0 := by
  unfold upTo
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right (not_le.2 (h b hb))

theorem list_ext (s : Side) : ∀ {l l' : Marks}, l.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) → (∀ a ∈ l, a.2 ≠ 0 ∧ 0 ≤ s.sign * a.1) →
    l'.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) → (∀ a ∈ l', a.2 ≠ 0 ∧ 0 ≤ s.sign * a.1) →
    (∀ r : ℝ, 0 ≤ r → upTo s l r = upTo s l' r) → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ h1 h2 h
    cases l' with
    | nil => rfl
    | cons b l' =>
      exfalso
      obtain ⟨n1, n2⟩ := h2 b List.mem_cons_self
      have k := h (s.sign * b.1) n2
      rw [upTo_cons, ite_eq_left le_rfl, upTo_zero (List.pairwise_cons.1 h1).1] at k
      exact n1 (by simpa [upTo] using k.symm)
  | cons a l ih =>
    intro l' h1 h2 h1' h2' h
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h1
    obtain ⟨n1, n2⟩ := h2 a List.mem_cons_self
    cases l' with
    | nil =>
      exfalso
      have k := h (s.sign * a.1) n2
      rw [upTo_cons, ite_eq_left le_rfl, upTo_zero p1] at k
      exact n1 (by simpa [upTo] using k)
    | cons b l' =>
      obtain ⟨q1, q2⟩ := List.pairwise_cons.1 h1'
      obtain ⟨m1, m2⟩ := h2' b List.mem_cons_self
      have e1 : s.sign * a.1 = s.sign * b.1 := by
        rcases lt_trichotomy (s.sign * a.1) (s.sign * b.1) with k | k | k
        · exfalso
          have e := h _ n2
          rw [upTo_cons, upTo_cons, ite_eq_left le_rfl, ite_eq_right (not_le.2 k), upTo_zero p1, upTo_zero fun c hc => k.trans (q1 c hc)] at e
          exact n1 (by simpa using e)
        · exact k
        · exfalso
          have e := h _ m2
          rw [upTo_cons, upTo_cons, ite_eq_left le_rfl, ite_eq_right (not_le.2 k), upTo_zero q1, upTo_zero fun c hc => k.trans (p1 c hc)] at e
          exact m1 (by simpa using e.symm)
      have e2 : a.2 = b.2 := by
        have e := h _ n2
        rw [upTo_cons, upTo_cons, ite_eq_left le_rfl, ite_eq_left e1.symm.le, upTo_zero p1, upTo_zero fun c hc => e1.trans_lt (q1 c hc)] at e
        simpa using e
      have e3 := ih p2 (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) q2 (fun c hc => h2' c (List.mem_cons_of_mem _ hc)) fun r hr => by
        have e := h r hr
        rw [upTo_cons, upTo_cons, e1, e2] at e
        exact add_left_cancel e
      rw [e3, Prod.ext (sg_inj e1) e2]

/-- **A word without idle marks is determined by its cumulatives.** -/
theorem word_ext {w w' : Word} (h : Tgt w) (h' : Tgt w') (e : ∀ s, ∀ r : ℝ, 0 ≤ r → w.cum s r = w'.cum s r) : w = w' := by
  have key : ∀ s, w.atSide s = w'.atSide s := fun s => list_ext s (h s).1 (h s).2 (h' s).1 (h' s).2 fun r hr => by
    have := e s r hr
    rwa [N7_3Fin.cum_eq h.ordered, N7_3Fin.cum_eq h'.ordered] at this
  have hl : w.left = w'.left := key .left
  have hr : w.right = w'.right := key .right
  cases w; cases w'
  simp only at hl hr
  rw [hl, hr]

theorem ready_same {v w : Word} (hv : v.ready) (hw : w.ordered) (h : ∀ s, w.cum s 0 = v.cum s 0) : w.ready := by
  refine ⟨hw, fun h1 => hv.2 ?_⟩
  rw [N8_2Arc.threshold_iff_cum] at h1 ⊢
  rwa [h, h] at h1

/-- `TightWord` is Borel. -/
theorem tight_meas {Ω : Type} [MeasurableSpace Ω] {w : Ω → Word} (hw : Measurable w) : MeasurableSet {ω | TightWord (w ω)} := by
  have hn : Measurable fun ω => ((w ω).left.length, (w ω).right.length) := N42_1WordReads.measurable_lengths.comp hw
  have g : ∀ s i, Measurable fun ω => ((w ω).atSide s).getD i (0, 0) := fun s i => (N42_1WordReads.measurable_getD s i).comp hw
  have hl : ∀ s, Measurable fun ω => ((w ω).atSide s).length := fun s => by cases s; exacts [hn.fst, hn.snd]
  have e : {ω | TightWord (w ω)} = (⋂ s : Bool, ⋂ i : ℕ, {ω | ((w ω).atSide (if s then .left else .right)).length ≤ i} ∪
        {ω | (((w ω).atSide (if s then .left else .right)).getD i (0, 0)).2 ≠ 0}) ∩
      ⋂ s : Bool, ⋂ i : ℕ, ⋂ j : ℕ, {ω | ¬ (i < j ∧ j < ((w ω).atSide (if s then .left else .right)).length)} ∪
        {ω | (((w ω).atSide (if s then .left else .right)).getD i (0, 0)).1 ≠ (((w ω).atSide (if s then .left else .right)).getD j (0, 0)).1} := by
    have z : ∀ l : Marks, (∀ m ∈ l, m.2 ≠ 0) ↔ ∀ i, l.length ≤ i ∨ (l.getD i (0, 0)).2 ≠ 0 := fun l => by
      constructor
      · intro h i
        by_cases hi : l.length ≤ i
        · exact Or.inl hi
        · rw [List.getD_eq_getElem _ _ (not_le.1 hi)]; exact Or.inr (h _ (List.getElem_mem _))
      · intro h m hm
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        have := (h i).resolve_left (not_le.2 hi)
        rwa [List.getD_eq_getElem _ _ hi] at this
    have d : ∀ l : Marks, (l.map Prod.fst).Nodup ↔ ∀ i j, ¬ (i < j ∧ j < l.length) ∨ (l.getD i (0, 0)).1 ≠ (l.getD j (0, 0)).1 := fun l => by
      rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem]
      constructor
      · intro h i j
        by_cases hi : i < j ∧ j < l.length
        · rw [List.getD_eq_getElem _ _ hi.2, List.getD_eq_getElem _ _ (hi.1.trans hi.2)]; exact Or.inr (h i j _ hi.2 hi.1)
        · exact Or.inl hi
      · intro h i j hi hj hij
        have := (h i j).resolve_left (not_not.2 ⟨hij, hj⟩)
        rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
    ext ω
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq, Bool.forall_bool]
    unfold TightWord
    rw [d, d]
    have : (∀ m ∈ (w ω).left ++ (w ω).right, m.2 ≠ 0) ↔ (∀ m ∈ (w ω).right, m.2 ≠ 0) ∧ ∀ m ∈ (w ω).left, m.2 ≠ 0 := by
      simp only [List.mem_append]
      exact ⟨fun h => ⟨fun m hm => h m (Or.inr hm), fun m hm => h m (Or.inl hm)⟩, fun h m hm => hm.elim (h.2 m) (h.1 m)⟩
    rw [this, z, z]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a, b⟩, d, c⟩
    · rintro ⟨⟨a, b⟩, d, c⟩; exact ⟨⟨a, b⟩, c, d⟩
  rw [e]
  refine (MeasurableSet.iInter fun s => .iInter fun i => ?_).inter (.iInter fun s => .iInter fun i => .iInter fun j => ?_)
  · exact (measurableSet_le (hl _) measurable_const).union (measurableSet_eq_fun (g _ i).snd measurable_const).compl
  · refine MeasurableSet.union ?_ (measurableSet_eq_fun (g _ i).fst (g _ j).fst).compl
    exact ((MeasurableSet.const (i < j)).inter (measurableSet_lt measurable_const (hl _))).compl

end IGBlueprint.Lib.N78_Mug
