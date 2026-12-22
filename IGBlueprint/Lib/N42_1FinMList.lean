import IGBlueprint.Lib.N30_2Rec

/-!
# Node 42.1: measurable operations on lists

Lengths, entries, cons, append, prefixes, images, sums and sorted finite sets of measurable families of
lists are measurable.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N30_2Rec

variable {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

theorem measurable_length : Measurable fun l : List α => l.length := by
  have h0 : ∀ i : ℕ, MeasurableSet {l : List α | l[i]? = none} := fun i =>
    (measurable_getElem?' i) (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))
  refine measurable_to_countable' fun n => ?_
  have e : (fun l : List α => l.length) ⁻¹' {n} =
      {l | l[n]? = none} ∩ ⋂ i : ℕ, ⋂ _ : i < n, {l | l[i]? = none}ᶜ := by
    ext l
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff,
      List.getElem?_eq_none_iff, not_le]
    exact ⟨fun h => ⟨h.le, fun i hi => h ▸ hi⟩, fun ⟨h1, h2⟩ => le_antisymm h1
      (not_lt.1 fun h => lt_irrefl _ (h2 _ h))⟩
  rw [e]
  exact (h0 n).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (h0 i).compl)

/-- Countably many cases. -/
theorem measurable_cases {n : Ω → ℕ} (hn : Measurable n) {F : ℕ → Ω → β} (hF : ∀ i, Measurable (F i)) :
    Measurable fun ω => F (n ω) ω :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => F p.2 p.1) hF).comp
    (measurable_id.prodMk hn)

theorem measurable_getD [Inhabited α] {l : Ω → List α} (hl : Measurable l) (i : ℕ) :
    Measurable fun ω => entry (l ω) i := (measurable_entry i).comp hl

theorem measurable_some₁ {a : Ω → α} (ha : Measurable a) : Measurable fun ω => some (a ω) := by
  by_cases h : Nonempty α
  · have : Inhabited α := ⟨h.some⟩
    exact measurable_some'.comp ha
  · have : IsEmpty Ω := ⟨fun ω => h ⟨a ω⟩⟩
    exact measurable_of_empty _

theorem measurable_cons {a : Ω → α} {l : Ω → List α} (ha : Measurable a) (hl : Measurable l) :
    Measurable fun ω => a ω :: l ω := by
  refine measurable_list_of fun k => ?_
  cases k with
  | zero => exact measurable_some₁ ha
  | succ k => exact (measurable_getElem?' k).comp hl

theorem measurable_append {l l' : Ω → List α} (hl : Measurable l) (hl' : Measurable l') :
    Measurable fun ω => l ω ++ l' ω := by
  refine measurable_list_of fun k => ?_
  have h1 : Measurable fun ω => (l ω).length := measurable_length.comp hl
  have e : (fun ω => (l ω ++ l' ω)[k]?) = fun ω =>
      (fun (n : ℕ) (ω : Ω) => if k < n then (l ω)[k]? else (l' ω)[k - n]?) (l ω).length ω := by
    funext ω
    exact List.getElem?_append
  rw [e]
  refine measurable_cases (F := fun (n : ℕ) (ω : Ω) => if k < n then (l ω)[k]? else (l' ω)[k - n]?) h1
    fun n => ?_
  by_cases h : k < n
  · simp only [h, ite_true]
    exact (measurable_getElem?' k).comp hl
  · simp only [h, ite_false]
    exact (measurable_getElem?' (α := α) (k - n)).comp hl'

theorem measurable_take {l : Ω → List α} (hl : Measurable l) (n : ℕ) :
    Measurable fun ω => (l ω).take n := by
  refine measurable_list_of fun k => ?_
  simp only [List.getElem?_take]
  by_cases h : k < n
  · simp only [h, ite_true]
    exact (measurable_getElem?' k).comp hl
  · simp only [h, ite_false]
    exact measurable_const

theorem measurable_nil : Measurable fun _ : Ω => ([] : List α) := measurable_const

theorem measurable_map [Inhabited α] {l : Ω → List α} (hl : Measurable l) {f : Ω → α → β}
    (hf : Measurable (Function.uncurry f)) : Measurable fun ω => (l ω).map (f ω) := by
  refine measurable_list_of fun k => ?_
  have e : (fun ω => ((l ω).map (f ω))[k]?) = fun ω =>
      if (l ω).length ≤ k then none else some (f ω (entry (l ω) k)) := by
    funext ω
    rw [List.getElem?_map]
    by_cases h : (l ω).length ≤ k
    · rw [ite_eq_left h, List.getElem?_eq_none h]
      rfl
    · rw [ite_eq_right h]
      have h' := not_le.1 h
      unfold entry
      rw [List.getElem?_eq_getElem h']
      rfl
  rw [e]
  exact Measurable.ite (measurableSet_le (measurable_length.comp hl) measurable_const) measurable_const
    (measurable_some₁ (hf.comp (measurable_id.prodMk (measurable_getD hl k))))

theorem measurable_reverse {l : Ω → List α} (hl : Measurable l) : Measurable fun ω => (l ω).reverse := by
  refine measurable_list_of fun k => ?_
  have e : (fun ω => (l ω).reverse[k]?) = fun ω =>
      (fun (n : ℕ) (ω : Ω) => if k < n then (l ω)[n - 1 - k]? else none) (l ω).length ω := by
    funext ω
    by_cases h : k < (l ω).length
    · simp only [h, ite_true]
      exact List.getElem?_reverse h
    · simp only [h, ite_false]
      exact List.getElem?_eq_none (by rw [List.length_reverse]; exact not_lt.1 h)
  rw [e]
  refine measurable_cases (F := fun (n : ℕ) (ω : Ω) => if k < n then (l ω)[n - 1 - k]? else none)
    (measurable_length.comp hl) fun n => ?_
  by_cases h : k < n
  · simp only [h, ite_true]
    exact (measurable_getElem?' (α := α) (n - 1 - k)).comp hl
  · simp only [h, ite_false]
    exact measurable_const

omit [MeasurableSpace α] in
theorem sum_map_eq [Inhabited α] (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (entry l i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    rw [add_comm]
    rfl

theorem measurable_sum_map [Inhabited α] {l : Ω → List α} (hl : Measurable l) {f : Ω → α → ℝ}
    (hf : Measurable (Function.uncurry f)) : Measurable fun ω => ((l ω).map (f ω)).sum := by
  simp only [sum_map_eq]
  exact measurable_cases (F := fun n ω => ∑ i ∈ Finset.range n, f ω (entry (l ω) i))
    (measurable_length.comp hl) fun n => Finset.measurable_sum _ fun i _ =>
      hf.comp (measurable_id.prodMk (measurable_getD hl i))

/-- Sorting a finite set of measurable points. -/
theorem measurable_sort {S : Ω → Finset ℝ} {p : ℕ → Ω → ℝ} {q : ℕ → Ω → Prop}
    (hp : ∀ j, Measurable (p j)) (hq : ∀ j, MeasurableSet {ω | q j ω})
    (h : ∀ ω y, y ∈ S ω ↔ ∃ j, q j ω ∧ p j ω = y) : Measurable fun ω => (S ω).sort := by
  refine measurable_list_of fun k => ?_
  -- the least point
  have hm : ∀ (S : Ω → Finset ℝ) (q : ℕ → Ω → Prop), (∀ j, MeasurableSet {ω | q j ω}) →
      (∀ ω y, y ∈ S ω ↔ ∃ j, q j ω ∧ p j ω = y) →
        MeasurableSet {ω | (S ω).Nonempty} ∧
          ∃ m : Ω → ℝ, Measurable m ∧ ∀ ω (h : (S ω).Nonempty), m ω = (S ω).min' h := by
    intro S q hq h
    have h1 : ∀ T : Set ℝ, MeasurableSet T → MeasurableSet {ω | ∃ y ∈ S ω, y ∈ T} := fun T hT => by
      have e : {ω | ∃ y ∈ S ω, y ∈ T} = ⋃ j, {ω | q j ω} ∩ p j ⁻¹' T := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, h]
        exact ⟨fun ⟨y, ⟨j, h1, h2⟩, h3⟩ => ⟨j, h1, h2 ▸ h3⟩, fun ⟨j, h1, h2⟩ => ⟨_, ⟨j, h1, rfl⟩, h2⟩⟩
      rw [e]
      exact MeasurableSet.iUnion fun j => (hq j).inter (hp j hT)
    have h2 : MeasurableSet {ω | (S ω).Nonempty} := by
      have := h1 univ MeasurableSet.univ
      simpa [Finset.Nonempty] using this
    refine ⟨h2, fun ω => if h : (S ω).Nonempty then (S ω).min' h else 0, ?_, fun ω h => by
      simp only [h, dite_true]⟩
    refine measurable_of_Iio fun c => ?_
    have e : (fun ω => if h : (S ω).Nonempty then (S ω).min' h else 0) ⁻¹' Iio c =
        {ω | ∃ y ∈ S ω, y ∈ Iio c} ∪ ({ω | (S ω).Nonempty}ᶜ ∩ {_ω | 0 < c}) := by
      ext ω
      by_cases h3 : (S ω).Nonempty
      · simp only [mem_preimage, h3, dite_true, mem_Iio, mem_union, mem_ofPred_eq,
          mem_inter_iff, mem_compl_iff, not_true_eq_false, false_and, or_false]
        exact ⟨fun h => ⟨_, (S ω).min'_mem h3, h⟩, fun ⟨y, hy, hc⟩ => ((S ω).min'_le y hy).trans_lt hc⟩
      · have h4 : ¬ ∃ y ∈ S ω, y < c := fun ⟨y, hy, _⟩ => h3 ⟨y, hy⟩
        simp only [mem_preimage, h3, dite_false, mem_Iio, mem_union, mem_ofPred_eq,
          mem_inter_iff, mem_compl_iff, not_false_eq_true, true_and, h4, false_or]
    rw [e]
    exact (h1 _ measurableSet_Iio).union (h2.compl.inter (MeasurableSet.const _))
  have hcons : ∀ (T : Finset ℝ) (h : T.Nonempty), T.sort = T.min' h :: (T.erase (T.min' h)).sort := by
    intro T h
    conv_lhs => rw [← Finset.insert_erase (T.min'_mem h)]
    exact Finset.sort_insert _ (fun y hy => T.min'_le y (Finset.mem_of_mem_erase hy))
      (Finset.notMem_erase _ _)
  induction k generalizing S q with
  | zero =>
    obtain ⟨h1, m, h2, h3⟩ := hm S q hq h
    have e : (fun ω => (S ω).sort[0]?) = fun ω => if (S ω).Nonempty then some (m ω) else none := by
      funext ω
      by_cases h4 : (S ω).Nonempty
      · rw [ite_eq_left h4, hcons _ h4, h3 ω h4]
        rfl
      · rw [ite_eq_right h4, Finset.not_nonempty_iff_eq_empty.1 h4]
        simp
    rw [e]
    exact Measurable.ite h1 (measurable_some₁ h2) measurable_const
  | succ k ih =>
    obtain ⟨h1, m, h2, h3⟩ := hm S q hq h
    have h5 := ih (S := fun ω => (S ω).erase (m ω)) (q := fun j ω => q j ω ∧ p j ω ≠ m ω)
      (fun j => (hq j).inter (measurableSet_eq_fun (hp j) h2).compl) (fun ω y => by
        rw [Finset.mem_erase, h]
        exact ⟨fun ⟨h6, j, h7, h8⟩ => ⟨j, ⟨h7, h8 ▸ h6⟩, h8⟩,
          fun ⟨j, ⟨h7, h9⟩, h8⟩ => ⟨h8 ▸ h9, j, h7, h8⟩⟩)
    have e : (fun ω => (S ω).sort[k + 1]?) = fun ω => ((S ω).erase (m ω)).sort[k]? := by
      funext ω
      by_cases h4 : (S ω).Nonempty
      · rw [hcons _ h4, h3 ω h4]
        rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 h4]
        simp
    rw [e]
    exact h5

end IGBlueprint.Lib.N42_1Fin
