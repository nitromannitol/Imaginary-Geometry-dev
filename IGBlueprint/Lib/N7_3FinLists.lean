import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N7_3FinWall
import IGBlueprint.Lib.N15_1Early

/-!
# Node 7.3: measurable words and walls

Lists of marks depending on a parameter: lengths, maps, sums and conditions on all entries are
measurable. The cumulatives and the regularity of words, and the values of walls, are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

theorem measurable_marks_iff {f : Ω → Marks} : Measurable f ↔ ∀ i : ℕ, Measurable fun ω => (f ω)[i]? :=
  ⟨fun h i => (measurable_pi_apply i).comp ((comap_measurable _).comp h),
    fun h => measurable_comap_iff.2 (Measurable.of_eval h)⟩

theorem measurable_len {l : Ω → Marks} (hl : Measurable l) : Measurable fun ω => (l ω).length := by
  have hle : ∀ n, MeasurableSet {ω | (l ω).length ≤ n} := fun n => by
    have e : {ω | (l ω).length ≤ n} = (fun ω => (l ω)[n]?) ⁻¹' {none} := by
      ext w; simp [List.getElem?_eq_none_iff]
    rw [e]
    exact measurable_marks_iff.1 hl n N2_3KK.measurableSet_none
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have e : (fun ω => (l ω).length) ⁻¹' {0} = {ω | (l ω).length ≤ 0} := by ext w; simp
    rw [e]; exact hle 0
  | succ m =>
    have e : (fun ω => (l ω).length) ⁻¹' {m + 1} =
        {ω | (l ω).length ≤ m + 1} \ {ω | (l ω).length ≤ m} := by
      ext w; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]; omega
    rw [e]; exact (hle _).diff (hle _)

theorem measurable_get {l : Ω → Marks} (hl : Measurable l) (i : ℕ) :
    Measurable fun ω => (l ω).getD i (0, 0) := by
  simp_rw [List.getD_eq_getElem?_getD]
  exact (N2_3KK.measurable_option_getD _).comp (measurable_marks_iff.1 hl i)

/-- A list is measurable when its length and its entries are. -/
theorem measurable_marks_of {l : Ω → Marks} (hl : Measurable fun ω => (l ω).length)
    (hg : ∀ i, Measurable fun ω => (l ω).getD i (0, 0)) : Measurable l := by
  refine measurable_marks_iff.2 fun i => ?_
  have e : (fun ω => (l ω)[i]?) = fun ω => if i < (l ω).length then some ((l ω).getD i (0, 0)) else none := by
    funext ω
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]
    · exact List.getElem?_eq_none_iff.2 (not_lt.1 h)
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const hl) (N21_3.measurable_some_comp (hg i))
    measurable_const

theorem measurable_map {l : Ω → Marks} (hl : Measurable l) {g : Ω × (ℝ × ℝ) → ℝ × ℝ}
    (hg : Measurable g) : Measurable fun ω => (l ω).map fun m => g (ω, m) := by
  refine measurable_marks_of (by simpa using measurable_len hl) fun i => ?_
  have e : (fun ω => ((l ω).map fun m => g (ω, m)).getD i (0, 0)) =
      fun ω => if i < (l ω).length then g (ω, (l ω).getD i (0, 0)) else (0, 0) := by
    funext ω
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
    · exact List.getD_eq_default _ _ (by simpa using h)
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_len hl))
    (hg.comp (measurable_id.prodMk (measurable_get hl i))) measurable_const

theorem measurable_cons {l : Ω → Marks} (hl : Measurable l) {m : Ω → ℝ × ℝ} (hm : Measurable m) :
    Measurable fun ω => m ω :: l ω := by
  refine measurable_marks_iff.2 fun i => ?_
  cases i with
  | zero => simpa using N21_3.measurable_some_comp hm
  | succ i => simpa using measurable_marks_iff.1 hl i

theorem list_sum_eq (l : Marks) (f : ℝ × ℝ → ℝ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i (0, 0)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_range_succ', ih, add_comm]

theorem measurable_sum {l : Ω → Marks} (hl : Measurable l) {f : Ω × (ℝ × ℝ) → ℝ} (hf : Measurable f) :
    Measurable fun ω => ((l ω).map fun m => f (ω, m)).sum := by
  simp_rw [list_sum_eq]
  have h1 : Measurable fun p : ℕ × Ω => ∑ i ∈ Finset.range p.1, f (p.2, (l p.2).getD i (0, 0)) := by
    refine measurable_from_prod_countable_right fun n => ?_
    exact Finset.measurable_sum (Finset.range n) fun i _ =>
      hf.comp (measurable_id.prodMk (measurable_get hl i))
  exact h1.comp ((measurable_len hl).prodMk measurable_id)

theorem forall_mem_iff (l : Marks) (P : ℝ × ℝ → Prop) :
    (∀ m ∈ l, P m) ↔ ∀ i, i < l.length → P (l.getD i (0, 0)) := by
  constructor
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · intro h m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [← List.getD_eq_getElem _ (0, 0) hi]
    exact h i hi

theorem measurableSet_forall_mem {l : Ω → Marks} (hl : Measurable l) {P : Set (Ω × (ℝ × ℝ))}
    (hP : MeasurableSet P) : MeasurableSet {ω | ∀ m ∈ l ω, (ω, m) ∈ P} := by
  simp_rw [forall_mem_iff, ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have h1 : MeasurableSet {ω | i < (l ω).length} := measurableSet_lt measurable_const (measurable_len hl)
  have h2 : MeasurableSet {ω | (ω, (l ω).getD i (0, 0)) ∈ P} :=
    (measurable_id.prodMk (measurable_get hl i)) hP
  convert h1.compl.union h2 using 1
  ext ω
  simp only [mem_iInter, mem_ofPred_eq, mem_union, mem_compl_iff]
  tauto

theorem pairwise_iff (l : Marks) (r : ℝ × ℝ → ℝ × ℝ → Prop) :
    l.Pairwise r ↔ ∀ i j, i < j → j < l.length → r (l.getD i (0, 0)) (l.getD j (0, 0)) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hij.trans hj)]
    exact h i j _ _ hij
  · intro h i j hi hj hij
    have := h i j hij hj
    rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi] at this

theorem measurableSet_pairwise {l : Ω → Marks} (hl : Measurable l) {r : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hr : MeasurableSet r) : MeasurableSet {ω | (l ω).Pairwise fun a b => (a, b) ∈ r} := by
  simp_rw [pairwise_iff, ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have h1 : MeasurableSet {ω | j < (l ω).length} := measurableSet_lt measurable_const (measurable_len hl)
  have h2 : MeasurableSet {ω | ((l ω).getD i (0, 0), (l ω).getD j (0, 0)) ∈ r} :=
    ((measurable_get hl i).prodMk (measurable_get hl j)) hr
  by_cases hij : i < j
  · convert h1.compl.union h2 using 1
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  · convert MeasurableSet.univ using 1
    ext ω
    simp [hij]

/-! ### Words -/

theorem measurable_word {l r : Ω → Marks} (hl : Measurable l) (hr : Measurable r) :
    Measurable fun ω => (⟨l ω, r ω⟩ : Word) := measurable_comap_iff.2 (hl.prodMk hr)

theorem measurable_lr : Measurable fun w : Word => (w.left, w.right) := comap_measurable _

theorem measurable_left : Measurable Word.left := measurable_fst.comp measurable_lr

theorem measurable_right : Measurable Word.right := measurable_snd.comp measurable_lr

theorem measurable_atSide (s : Side) : Measurable fun w : Word => w.atSide s := by
  cases s
  · exact measurable_left
  · exact measurable_right

theorem cum_list (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun m => if |m.1| ≤ r then m.2 else 0).sum := by
  have h : ∀ l : Marks, (l.map fun m => if |m.1| ≤ r then m.2 else 0).sum =
      ∑ i : Fin l.length, if |(l.get i).1| ≤ r then (l.get i).2 else 0 := by
    intro l
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem]
  rw [h]
  cases s
  · exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
  · exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl

theorem measurable_cum (s : Side) : Measurable fun p : Word × ℝ => p.1.cum s p.2 := by
  simp_rw [cum_list]
  refine measurable_sum (Ω := Word × ℝ) ((measurable_atSide s).comp measurable_fst)
    (f := fun q => if |q.2.1| ≤ q.1.2 then q.2.2 else 0) ?_
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

end IGBlueprint.Lib.N7_3Fin
