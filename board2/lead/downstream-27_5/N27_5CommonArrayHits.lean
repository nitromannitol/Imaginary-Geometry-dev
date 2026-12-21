import IGBlueprint.Lib.N27_5ArrayCompletion

/-! The positive local tests of two different prescribed marginal
rays are realized in one reference array whenever their actual
retained-field reads agree. Both sets of test successes are carried
on the original probability. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5CommonArrayHits
open N27_5ArrayCompletion N27_5ArrayHits N27_5CommonCompletion N27_5FamilyKernel

variable {Ω A H X : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace H] [MeasurableSpace X]
  [StandardBorelSpace H] [Nonempty H] [MeasurableEq A]

/-- A completed reference array succeeds in each countable test
whose positive conditional probability has been read using its
completed field. The tests may also depend on the original sample. -/
theorem ae_completed_array_hits (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure H) [IsProbabilityMeasure Q] {read : Ω→A} {ref : H→A}
    (hread : Measurable read) (href : Measurable ref)
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)]
    (e : ℕ→ℕ→ℕ) (he : ∀ i,Function.Injective (e i))
    (hCopy : ∀ i j,K (e i j)=K (e i 0))
    (S : ℕ→ℕ→Set ((Ω×H)×X)) (hS : ∀ n i,MeasurableSet (S n i))
    (D : ℕ→Set (Ω×H)) (hD : ∀ n,MeasurableSet (D n))
    (hPos : ∀ n,∀ᵐ y∂P ⊗ₘ (condDistrib id ref Q).comap read hread,
      y∈D n→∃ i,0<K (e i 0) y.2 {x | (y,x)∈S n i}) :
    ∀ᵐ p∂P ⊗ₘ (completeArray (condDistrib id ref Q) K).comap read hread,
      ∀ n,(p.1,p.2.1)∈D n→∃ i j,((p.1,p.2.1),p.2.2 (e i j))∈S n i := by
  let C := condDistrib id ref Q
  let N := P ⊗ₘ C.comap read hread
  let M := P ⊗ₘ (completeArray C K).comap read hread
  letI : IsProbabilityMeasure N := inferInstance
  have hAssoc : M.map MeasurableEquiv.prodAssoc.symm=
      N ⊗ₘ (productKernel K).comap Prod.snd measurable_snd :=
    completion_assoc P read hread C K
  apply ae_all_iff.2
  intro n
  have h := ae_conditional_array_hit K measurable_snd e he hCopy (S n) (hS n) (hD n) (hPos n)
  rw [←hAssoc] at h
  exact ae_of_ae_map MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable h

/-- With the one fixed reference completion kernel, retain field
agreement, all desired auxiliary typical assertions, and all the
countable success tests of both prescribed marginals. -/
theorem ae_common_reference_array (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure H) [IsProbabilityMeasure Q]
    {read₁ read₂ : Ω→A} {ref : H→A}
    (h₁ : Measurable read₁) (h₂ : Measurable read₂) (href : Measurable ref)
    (hAC₁ : P.map read₁≪Q.map ref) (hAC₂ : P.map read₂≪Q.map ref)
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)]
    {Typical : H×(ℕ→X)→Prop} (hTypical : ∀ᵐ a∂Q ⊗ₘ productKernel K,Typical a)
    {Good₁ Good₂ : Ω→H×(ℕ→X)→Prop}
    (hGood₁ : ∀ᵐ p∂P ⊗ₘ (completeArray (condDistrib id ref Q) K).comap read₁ h₁,Good₁ p.1 p.2)
    (hGood₂ : ∀ᵐ p∂P ⊗ₘ (completeArray (condDistrib id ref Q) K).comap read₂ h₂,Good₂ p.1 p.2) :
    ∀ᵐ ω∂P,read₁ ω=read₂ ω→∃ a,ref a.1=read₁ ω ∧ Typical a ∧ Good₁ ω a ∧ Good₂ ω a := by
  let L := completeArray (condDistrib id ref Q) K
  have hR : ∀ᵐ p∂P ⊗ₘ L.comap read₁ h₁,ref p.2.1=read₁ p.1 :=
    Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (href.comp measurable_snd.fst) (h₁.comp measurable_fst))
      (ae_array_read_agrees P Q h₁ href hAC₁ K)
  have hT := (completed_array_marginal_ac P Q h₁ href hAC₁ K).2
  have hTypical₁ := ae_of_ae_map measurable_snd.aemeasurable (hT.ae_le hTypical)
  have hAll₁ : ∀ᵐ p∂P ⊗ₘ L.comap read₁ h₁,
      ref p.2.1=read₁ p.1 ∧ Typical p.2 ∧ Good₁ p.1 p.2 :=
    hR.and (hTypical₁.and hGood₁)
  have hR₂ : ∀ᵐ p∂P ⊗ₘ L.comap read₂ h₂,ref p.2.1=read₂ p.1 :=
    Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (href.comp measurable_snd.fst) (h₂.comp measurable_fst))
      (ae_array_read_agrees P Q h₂ href hAC₂ K)
  filter_upwards [ae_same_completion L h₁ h₂ hAll₁ (hR₂.and hGood₂)] with ω hω
  intro he
  obtain ⟨a,⟨hr,hT,hG₁⟩,_,hG₂⟩ := hω he
  exact ⟨a,hr,hT,hG₁,hG₂⟩

end IGBlueprint.Lib.N27_5CommonArrayHits

#print axioms IGBlueprint.Lib.N27_5CommonArrayHits.ae_completed_array_hits
#print axioms IGBlueprint.Lib.N27_5CommonArrayHits.ae_common_reference_array
