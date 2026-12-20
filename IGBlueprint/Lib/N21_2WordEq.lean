import IGBlueprint.Lib.N21_1ParamWord

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

theorem measurableSet_word_eq {Ω : Type} [MeasurableSpace Ω] {f g : Ω→CircleWord}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x=g x} := by
  have he : {x | f x=g x}=⋃ n : ℕ,({x | (f x).data.length=n}∩
      {x | (g x).data.length=n})∩{x | readParamWord n (f x)=readParamWord n (g x)} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    constructor
    · intro h
      exact ⟨(f x).data.length,⟨rfl,congrArg (fun a : CircleWord=>a.data.length) h.symm⟩,
        congrArg (readParamWord (f x).data.length) h⟩
    · rintro ⟨n,⟨hn,hm⟩,h⟩
      rw [← paramWord_read n hn,← paramWord_read n hm,h]
  rw [he]
  exact MeasurableSet.iUnion fun n=>
    ((measurableSet_eq_fun (measurable_wordLength.comp hf) measurable_const).inter
      (measurableSet_eq_fun (measurable_wordLength.comp hg) measurable_const)).inter
      (measurableSet_eq_fun ((measurable_readParamWord n).comp hf) ((measurable_readParamWord n).comp hg))

end IGBlueprint.Lib.N21_2
