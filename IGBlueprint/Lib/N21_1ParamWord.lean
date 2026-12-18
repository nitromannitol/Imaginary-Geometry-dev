import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N21_1DiskMarginal

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk

/-- A fixed number of radial force labels, with all lifted turns and
signed weights retained. -/
abbrev ParamWord (N : ℕ) := ℝ × (Fin N → ℝ × ℝ × ℤ)

def paramWord (N : ℕ) (u : ParamWord N) : CircleWord := ⟨u.1,List.ofFn u.2⟩

@[simp] theorem paramWord_length (N : ℕ) (u : ParamWord N) : (paramWord N u).data.length=N := List.length_ofFn

theorem measurable_paramWord (N : ℕ) : Measurable (paramWord N) := by
  apply measurable_comap_iff.2
  refine measurable_fst.prodMk ?_
  apply measurable_comap_iff.2
  apply Measurable.of_eval
  intro i
  change Measurable fun u : ParamWord N => (List.ofFn u.2)[i]?
  by_cases hi : i < N
  · simp only [List.getElem?_ofFn,hi,dif_pos]
    exact measurable_some' ((measurable_pi_apply (⟨i,hi⟩:Fin N)).comp measurable_snd)
  · simp only [List.getElem?_ofFn,hi,dif_neg]
    exact measurable_const

/-- The original finite list length is a Borel variable. -/
theorem measurable_wordLength : Measurable fun a : CircleWord => a.data.length := by
  have hle : ∀ n,MeasurableSet {a : CircleWord | a.data.length ≤ n} := fun n => by
    have he : {a : CircleWord | a.data.length ≤ n}=(fun a : CircleWord => a.data[n]?) ⁻¹' {none} := by
      ext a; simp [List.getElem?_eq_none_iff]
    rw [he]
    exact measurable_getElem n (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have he : (fun a : CircleWord => a.data.length) ⁻¹' {0}={a | a.data.length ≤ 0} := by ext a;simp
    rw [he];exact hle 0
  | succ m =>
    have he : (fun a : CircleWord => a.data.length) ⁻¹' {m+1}={a | a.data.length ≤ m+1} \ {a | a.data.length ≤ m} := by
      ext a;simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_ofPred_eq];omega
    rw [he];exact (hle _).diff (hle _)

/-- The usual default-value read on an option is measurable. -/
theorem measurable_option_getD {α : Type} [MeasurableSpace α] (d : α) :
    Measurable fun o : Option α => o.getD d := by
  intro S hS
  have he : (fun o : Option α => o.getD d) ⁻¹' S=(if d∈S then {none} else ∅)∪some '' S := by
    ext o
    cases o <;> by_cases hd : d∈S <;> simp [hd]
  rw [he]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_,hS,rfl⟩))
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · exact MeasurableSet.empty

/-- Read an arbitrary word into a fixed-length parameter space. Missing
labels have default zero entries, used only off the designated length. -/
def readParamWord (N : ℕ) (a : CircleWord) : ParamWord N :=
  (a.w,fun i => (a.data[i.val]?).getD (0,0,0))

theorem measurable_readParamWord (N : ℕ) : Measurable (readParamWord N) :=
  measurable_cw.prodMk (Measurable.of_eval fun i => (measurable_option_getD (0,0,0)).comp (measurable_getElem i.val))

theorem paramWord_read (N : ℕ) {a : CircleWord} (ha : a.data.length=N) : paramWord N (readParamWord N a)=a := by
  have hd : (paramWord N (readParamWord N a)).data=a.data := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N
    · have hip : i < a.data.length := by rwa [ha]
      simp [paramWord,readParamWord,List.getElem?_ofFn,hi,List.getElem?_eq_getElem hip]
    · have hn : a.data.length ≤ i := by rw [ha];exact not_lt.1 hi
      simp [paramWord,List.getElem?_ofFn,hi,List.getElem?_eq_none hn]
  change CircleWord.mk a.w (List.ofFn (readParamWord N a).2) = a
  change List.ofFn (readParamWord N a).2 = a.data at hd
  rw [hd]

/-- Extending measurable fixed-length families by the measurable length
partition gives a Borel family on arbitrary finite words. -/
theorem measurable_word_of_fixedLength {Y : Type} [MeasurableSpace Y] {f : CircleWord → Y}
    (hf : ∀ N,Measurable (f ∘ paramWord N)) : Measurable f := by
  have he : f=fun a => f (paramWord a.data.length (readParamWord a.data.length a)) := by
    funext a
    rw [paramWord_read _ rfl]
  rw [he]
  intro S hS
  have h : {a : CircleWord | f (paramWord a.data.length (readParamWord a.data.length a))∈S}=
      ⋃ N : ℕ,{a | a.data.length=N} ∩ (paramWord N ∘ readParamWord N) ⁻¹' (f ⁻¹' S) := by
    ext a
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,Function.comp_apply]
    constructor
    · intro ha
      exact ⟨_,rfl,ha⟩
    · rintro ⟨N,hN,hf⟩
      rwa [hN]
  change MeasurableSet {a : CircleWord | f (paramWord a.data.length (readParamWord a.data.length a))∈S}
  rw [h]
  exact MeasurableSet.iUnion fun N => (measurableSet_eq_fun measurable_wordLength measurable_const).inter
    (((hf N).comp (measurable_readParamWord N)) hS)

end IGBlueprint.Lib.N21_1Pair
