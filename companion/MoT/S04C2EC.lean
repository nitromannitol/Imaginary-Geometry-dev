import MoT.S04C2EB
import MoT.S04J0

/-!
# The marks in a set, listed in the order of the labels: measurability

`idx r A k` is the entry with place `k` (a Borel function of `r`); `lst r A` is a Borel version of `nthIn r A`, equal to it if `Nice r A`, and `none` if not;
it does not see the enumeration (`lst_same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Sk04
open scoped NNReal ENNReal Classical

namespace MoT.S04C2E

variable {A : Set HField}

theorem measurable_fieldAt (j : ℕ) : Measurable fun r : RawChain HField => fieldAt r j := by
  have e : (fun r : RawChain HField => fieldAt r j) = (fun o : Option (ℝ × HField) => o.elim 0 Prod.snd) ∘ fun r : RawChain HField => r j := by
    funext r; simp only [fieldAt, Function.comp]; cases r j <;> rfl
  rw [e]; exact (S04J0.measurable_elim 0 measurable_snd).comp (measurable_pi_apply j)

theorem measurable_lab (j : ℕ) : Measurable fun r : RawChain HField => lab r j := by
  have e : (fun r : RawChain HField => lab r j) = (fun o : Option (ℝ × HField) => o.elim 0 Prod.fst) ∘ fun r : RawChain HField => r j := by
    funext r; simp only [lab, Function.comp]; cases r j <;> rfl
  rw [e]; exact (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply j)

theorem measurableSet_isSome {X : Type} [MeasurableSpace X] (j : ℕ) : MeasurableSet {r : ℕ → Option X | (r j).isSome} := by
  have h : Measurable fun r : ℕ → Option X => (r j).elim false fun _ => true :=
    (S04J0.measurable_elim false (measurable_const (a := true))).comp (measurable_pi_apply j)
  have e : {r : ℕ → Option X | (r j).isSome} = (fun r : ℕ → Option X => (r j).elim false fun _ => true) ⁻¹' {true} := by
    ext r; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]; cases r j <;> simp
  rw [e]; exact h (measurableSet_singleton _)

theorem measurableSet_ent (hA : MeasurableSet A) (j : ℕ) : MeasurableSet {r : RawChain HField | j ∈ ent r A} :=
  (measurableSet_isSome j).inter (measurable_fieldAt j hA)

/-- The number of members of a random set of integers. -/
theorem measurableSet_ncard {α : Type*} [MeasurableSpace α] {D : α → Set ℕ} (hD : ∀ j, MeasurableSet {a | j ∈ D a}) (k : ℕ) :
    MeasurableSet {a | (D a).Finite ∧ (D a).ncard = k} := by
  have e : {a | (D a).Finite ∧ (D a).ncard = k} = ⋃ F : {F : Finset ℕ // F.card = k}, ⋂ j, {a | j ∈ D a ↔ j ∈ F.1} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1.toFinset, by rw [← h2, ncard_eq_toFinset_card _ h1]⟩, fun j => by simp⟩
    · rintro ⟨⟨F, hF⟩, h⟩
      have : D a = F := by ext j; exact h j
      rw [this]; exact ⟨F.finite_toSet, by rw [ncard_coe_finset, hF]⟩
  rw [e]
  refine MeasurableSet.iUnion fun F => MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ F.1
  · simpa [hj] using hD j
  · have e : {a | j ∈ D a ↔ j ∈ F.1} = {a | j ∈ D a}ᶜ := by ext a; simp [hj]
    rw [e]; exact (hD j).compl

theorem measurableSet_below (hA : MeasurableSet A) (i k : ℕ) : MeasurableSet {r : RawChain HField | (below r A i).Finite ∧ (below r A i).ncard = k} := by
  refine measurableSet_ncard (fun j => ?_) k
  simp only [below_eq]
  exact (measurableSet_ent hA j).inter (measurableSet_lt (measurable_lab j) (measurable_lab i))

theorem measurableSet_isNth (hA : MeasurableSet A) (k i : ℕ) : MeasurableSet {r : RawChain HField | IsNth r A k i} := by
  have e : {r : RawChain HField | IsNth r A k i} = {r | i ∈ ent r A} ∩ {r | (below r A i).Finite ∧ (below r A i).ncard = k} := by
    ext r; simp only [IsNth, ent, below, mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [e]; exact (measurableSet_ent hA i).inter (measurableSet_below hA i k)

theorem measurableSet_nice (hA : MeasurableSet A) : MeasurableSet {r : RawChain HField | Nice r A} := by
  have e : {r : RawChain HField | Nice r A} = (⋂ i, ⋂ j, {r | i ∈ ent r A ∧ j ∈ ent r A ∧ lab r i = lab r j → i = j}) ∩
      ⋂ i, {r | i ∈ ent r A → ∃ k, (below r A i).Finite ∧ (below r A i).ncard = k} := by
    ext r
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨fun i j hij => h.inj hij.1 hij.2.1 hij.2.2, fun i hi => ⟨_, h.fin i hi, rfl⟩⟩,
      fun h => ⟨fun i hi j hj hij => h.1 i j ⟨hi, hj, hij⟩, fun i hi => (h.2 i hi).choose_spec.1⟩⟩
  rw [e]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun i => ?_)
  · exact ((measurableSet_ent hA i).inter ((measurableSet_ent hA j).inter (measurableSet_eq_fun (measurable_lab i) (measurable_lab j)))).imp
      (MeasurableSet.const _)
  · refine (measurableSet_ent hA i).imp ?_
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_below hA i k

theorem exists_idx (r : RawChain HField) (A : Set HField) (k : ℕ) : ∃ n, IsNth r A k n ∨ ¬ ∃ i, IsNth r A k i := by
  by_cases h : ∃ i, IsNth r A k i
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr h⟩

/-- The first entry with place `k` (`0` if there is none). -/
def idx (r : RawChain HField) (A : Set HField) (k : ℕ) : ℕ := Nat.find (exists_idx r A k)

theorem measurableSet_exists (hA : MeasurableSet A) (k : ℕ) : MeasurableSet {r : RawChain HField | ∃ i, IsNth r A k i} := by
  simp only [ofPred_exists]; exact MeasurableSet.iUnion fun i => measurableSet_isNth hA k i

theorem measurable_idx (hA : MeasurableSet A) (k : ℕ) : Measurable fun r : RawChain HField => idx r A k :=
  measurable_find _ fun i => (measurableSet_isNth hA k i).union (measurableSet_exists hA k).compl

theorem Nice.idx_rk {r : RawChain HField} (H : Nice r A) {i : ℕ} (hi : i ∈ ent r A) : idx r A (rk r A i) = i := by
  have h := Nat.find_spec (exists_idx r A (rk r A i))
  have h1 := H.isNth.1 (h.resolve_right fun h => h ⟨i, H.isNth.2 ⟨hi, rfl⟩⟩)
  exact H.rk_inj h1.1 hi h1.2

/-- A Borel version of the list. -/
def lst (r : RawChain HField) (A : Set HField) (k : ℕ) : Option HField :=
  if Nice r A ∧ ∃ i, IsNth r A k i then some (fieldAt r (idx r A k)) else none

theorem Nice.lst_eq {r : RawChain HField} (H : Nice r A) : lst r A = nthIn r A := by
  funext k
  by_cases h : ∃ i, IsNth r A k i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨h1, rfl⟩ := H.isNth.1 hi
    rw [lst, ite_eq_left ⟨H, i, hi⟩, H.idx_rk h1, H.nthIn_rk h1]
  · rw [lst, ite_eq_right fun h' => h h'.2, nthIn, dite_eq_right h]

theorem measurable_lst (hA : MeasurableSet A) : Measurable fun r : RawChain HField => lst r A := by
  refine measurable_pi_iff.2 fun k => Measurable.ite ((measurableSet_nice hA).inter (measurableSet_exists hA k)) ?_ measurable_const
  refine measurable_some.comp ?_
  have h : Measurable fun p : ℕ × RawChain HField => fieldAt p.2 p.1 := measurable_from_prod_countable_right fun j => measurable_fieldAt j
  exact h.comp ((measurable_idx hA k).prodMk measurable_id)

/-- The Borel version does not see the enumeration. -/
theorem lst_same {r s : RawChain HField} (h : SamePoints r s) : lst r A = lst s A := by
  by_cases H : Nice r A
  · rw [H.lst_eq, (nice_same h H).1.lst_eq, nthIn_same h H]
  · have H' : ¬ Nice s A := fun H' => H (nice_same (samePoints_symm h) H').1
    funext k
    rw [lst, lst, ite_eq_right fun h => H h.1, ite_eq_right fun h => H' h.1]

end MoT.S04C2E
