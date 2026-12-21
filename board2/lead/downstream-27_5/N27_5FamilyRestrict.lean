import IGBlueprint.Lib.N27_5FamilyKernel
import IGBlueprint.Lib.N21_2GivenRecode

/-! A fixed injective subfamily of the single ordinary reference
array is an OrdinaryFamily with the same original field. This
allows all countable ShortHelpers and two-label survey tests to
be imposed on that same reference experiment. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5FamilyRestrict

/-- Conditional independence is preserved under a deterministic
injective reindexing of the original coordinates. -/
theorem independentOver_reindex {Ω A X ι κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X] [Nonempty X]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→A} {a : Ω→ι→X}
    (ha : IndependentOver P h a) (e : κ→ι) (he : Function.Injective e) :
    IndependentOver P h (fun ω i=>a ω (e i)) := by
  obtain ⟨M,hM,hInd⟩ := ha
  obtain ⟨K,hK,hKM,_⟩ := N1_1.map_pair_eq_compProd hM
  letI := hK
  let sub (x : ι→X) (i : κ) := x (e i)
  have hSub : Measurable sub := measurable_pi_iff.2 fun i=>measurable_pi_apply (e i)
  let L := K.map sub
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hSub
  have hGiven : Given P h (fun ω=>sub (a ω)) L := by
    exact N21_2.given_recode hM measurable_id (hSub.comp measurable_snd) L
      (hKM.mono fun x hx=>by rw [Kernel.map_apply _ hSub,hx])
  refine ⟨L,hGiven,?_⟩
  filter_upwards [hInd,hKM] with x hx heq
  letI : IsProbabilityMeasure (M x) := heq ▸ inferInstanceAs (IsProbabilityMeasure (K x))
  have hm : ∀ i : κ,Measurable (fun z : ι→X=>z (e i)) := fun i=>measurable_pi_apply _
  letI : ∀ i : κ,IsProbabilityMeasure ((M x).map (fun z : ι→X=>z (e i))) :=
    fun i=>(Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).2 inferInstance
  have hind := hx.precomp he
  have hMapEq := hind.map_fun_eq_infinitePi_map hm
  have hLaw : L x=Measure.infinitePi (fun i : κ=>(M x).map (fun z=>z (e i))) := by
    rw [Kernel.map_apply _ hSub,heq]
    exact hMapEq
  rw [hLaw]
  exact iIndepFun_infinitePi (X:=fun _ z=>z) (fun _=>measurable_id)

/-- Every deterministic injective selection, including a pair of
distinct labels or a receiver followed by its fixed dense list,
is a family on the very same probability and physical field. -/
theorem ordinaryFamily_reindex {Ω ι κ : Type*} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} {P : Measure Ω} {z : ι→ℂ} {θ : ι→ℝ}
    {h : Ω→Fld b.U} {γ : Ω→ι→Ray} (hF : OrdinaryFamily b k P z θ h γ)
    (e : κ→ι) (he : Function.Injective e) :
    OrdinaryFamily b k P (z∘e) (θ∘e) h (fun ω i=>γ ω (e i)) := by
  obtain ⟨hk,hB,hP,hH,hEach,hInd⟩ := hF
  letI := hP
  exact ⟨hk,hB,hP,hH,fun i=>hEach (e i),independentOver_reindex hInd e he⟩

end IGBlueprint.Lib.N27_5FamilyRestrict

#print axioms IGBlueprint.Lib.N27_5FamilyRestrict.independentOver_reindex
#print axioms IGBlueprint.Lib.N27_5FamilyRestrict.ordinaryFamily_reindex
