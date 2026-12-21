import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N4_6Rs

/-! Finite lists described by their length and a padded countable array.
The code and decoding preserve every coordinate, including repeated labels. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1ListCode

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

/-- The observation on lists is the padded optional coordinate array. -/
theorem measurable_get (i : ℕ) : Measurable (fun l : List A => l[i]?) :=
  (measurable_pi_apply i).comp (comap_measurable fun l : List A => fun n : ℕ => l[n]?)

theorem measurable_length : Measurable (List.length : List A → ℕ) := by
  have hle (n : ℕ) : MeasurableSet {l : List A | l.length ≤ n} := by
    have he : {l : List A | l.length ≤ n} = (fun l : List A => l[n]?) ⁻¹' {none} := by
      ext l
      simp [List.getElem?_eq_none_iff]
    rw [he]
    exact measurable_get n (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have he : (fun l : List A => l.length) ⁻¹' {0} = {l | l.length ≤ 0} := by ext l; simp
    rw [he]
    exact hle 0
  | succ n =>
    have he : (fun l : List A => l.length) ⁻¹' {n+1} = {l | l.length ≤ n+1} \ {l | l.length ≤ n} := by
      ext l
      simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_setOf_eq]
      omega
    rw [he]
    exact (hle _).diff (hle _)

/-- Defaulted coordinates of any measurable finite labelled list. -/
theorem measurable_getD (d : A) (i : ℕ) : Measurable fun l : List A => l.getD i d := by
  simpa [List.getD_eq_getElem?_getD,Function.comp_def] using (N21_1Pair.measurable_option_getD d).comp (measurable_get i)

/-- Finite list constructors at a fixed length are Borel. -/
theorem measurable_ofFn {n : ℕ} : Measurable (List.ofFn : (Fin n → A) → List A) := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun f : Fin n → A => (List.ofFn f)[i]?)
  by_cases hi : i < n
  · have he : (fun f : Fin n → A => (List.ofFn f)[i]?) = fun f => some (f ⟨i,hi⟩) := by
      funext f
      simp [hi]
    rw [he]
    exact N21_3.measurable_some_comp (measurable_pi_apply _)
  · have he : (fun f : Fin n → A => (List.ofFn f)[i]?) = fun _ => none := by
      funext f
      simp [hi]
    rw [he]
    exact measurable_const

/-- Variable-length list construction in a standard countable code. -/
def decode (p : ℕ × (ℕ → A)) : List A := List.ofFn fun i : Fin p.1 => p.2 i

theorem measurable_decode : Measurable (decode : ℕ × (ℕ → A) → List A) := by
  have h : Measurable fun p : (ℕ → A) × ℕ => List.ofFn fun i : Fin p.2 => p.1 i := by
    refine measurable_from_prod_countable_left fun n => ?_
    exact measurable_ofFn.comp (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply i.val)
  exact h.comp measurable_swap

/-- Encoding followed by decoding reads the exact list. -/
def code (d : A) (l : List A) : ℕ × (ℕ → A) := (l.length,fun i => l.getD i d)

theorem measurable_code (d : A) : Measurable (code d) :=
  measurable_length.prodMk (measurable_pi_iff.2 fun i => measurable_getD d i)

theorem decode_code (d : A) (l : List A) : decode (code d l) = l := by
  unfold decode code
  convert List.ofFn_get l using 2
  funext i
  simp [List.getD_eq_getElem?_getD]

/-- Transport the codes along a measurable map of individual labels. -/
theorem measurable_map_list {f : A → B} (hf : Measurable f) : Measurable (List.map f) := by
  classical
  apply measurable_comap_iff.2
  apply measurable_pi_iff.2
  intro i
  have hm : Measurable fun o : Option A => o.map f := by
    refine measurable_generateFrom fun S hS => ?_
    rcases hS with rfl | ⟨T,hT,rfl⟩
    · have he : (fun o : Option A => o.map f) ⁻¹' {none} = {none} := by ext o; cases o <;> simp
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    · have he : (fun o : Option A => o.map f) ⁻¹' (some '' T) = some '' (f ⁻¹' T) := by
        ext o
        cases o <;> simp
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_,hf hT,rfl⟩)
  change Measurable (fun l : List A => (l.map f)[i]?)
  simp only [List.getElem?_map]
  change Measurable ((fun o : Option A => o.map f) ∘ fun l : List A => l[i]?)
  exact hm.comp (measurable_get i)

end IGBlueprint.Lib.N42_1ListCode

#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_decode
#print axioms IGBlueprint.Lib.N42_1ListCode.decode_code
#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_map_list
