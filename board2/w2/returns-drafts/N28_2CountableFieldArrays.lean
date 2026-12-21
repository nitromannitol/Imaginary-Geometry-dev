import IGBlueprint.Lib.N28_2ArrayCompletion
import IGBlueprint.Lib.N28_2CountableReferenceCompletion

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- A countable family of complete fields is realized together
with its own original conditional independent helper array.
Every individual joint law retains the full original observation,
the completed field, and the conditional product of its actual
helper kernels. This is stronger than retaining only marginal
laws and is the form needed for shrinking bank-trial selection. -/
theorem complete_countable_field_arrays {X : Type*} [MeasurableSpace X]
    {A H Z : ℕ→Type*} [∀ n,MeasurableSpace (A n)] [∀ n,MeasurableEq (A n)]
    [∀ n,MeasurableSpace (H n)] [∀ n,StandardBorelSpace (H n)] [∀ n,Nonempty (H n)]
    [∀ n,MeasurableSpace (Z n)] [∀ n,StandardBorelSpace (Z n)] [∀ n,Nonempty (Z n)]
    (P : Measure X) [IsProbabilityMeasure P] (ν : (n : ℕ)→Measure (H n))
    [∀ n,IsProbabilityMeasure (ν n)] (F : (n : ℕ)→X→A n) (G : (n : ℕ)→H n→A n)
    (hF : ∀ n,Measurable (F n)) (hG : ∀ n,Measurable (G n))
    (hAC : ∀ n,P.map (F n)≪(ν n).map (G n))
    (K : (n : ℕ)→ℕ→Kernel (H n) (Z n)) [∀ n i,IsMarkovKernel (K n i)] :
    let C := fun n=>P⊗ₘ((condDistrib id (G n) (ν n)).comap (F n) (hF n))
    let L := fun n=>arrayKernel (K n)
    let R := fun n=>C n⊗ₘ((L n).comap Prod.snd measurable_snd)
    ∃ Q : Measure (X×((n : ℕ)→H n×(ℕ→Z n))),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧
      (∀ n,Q.map (fun x=>((x.1,(x.2 n).1),(x.2 n).2))=R n) ∧
      (∀ n,Q.map (fun x=>x.2 n)≪ν n⊗ₘ L n) ∧
      ∀ᵐ x∂Q,∀ n,G n (x.2 n).1=F n x.1 := by
  intro C L R
  have hR (n : ℕ) := complete_field_then_array P (ν n) (F n) (hF n) (G n) (hG n) (hAC n) (K n)
  letI (n : ℕ) : IsProbabilityMeasure (R n) := (hR n).1
  let S (n : ℕ) := (R n).map (fun x=> (x.1.1,(x.1.2,x.2)))
  have hSm (n : ℕ) : Measurable (fun x : (X×H n)×(ℕ→Z n)=>(x.1.1,(x.1.2,x.2))) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  letI (n : ℕ) : IsProbabilityMeasure (S n) := (Measure.isProbabilityMeasure_map_iff (hSm n).aemeasurable).2 inferInstance
  have hSP (n : ℕ) : (S n).map Prod.fst=P := by rw [S,Measure.map_map measurable_fst (hSm n)];exact (hR n).2.1
  obtain ⟨κ,hκ,hκP,hκS⟩ := glue_countable_extensions P S hSP
  letI := hκ
  let Q := P⊗ₘ κ
  have hObs (n : ℕ) : Q.map (fun x=>((x.1,(x.2 n).1),(x.2 n).2))=R n := by
    let U := fun x : X×(H n×(ℕ→Z n))=>((x.1,x.2.1),x.2.2)
    have hUm : Measurable U := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
    rw [show (fun x : X×((n : ℕ)→H n×(ℕ→Z n))=>((x.1,(x.2 n).1),(x.2 n).2))=
      U∘(fun x=>(x.1,x.2 n)) from rfl,
      ←Measure.map_map hUm (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)),hκS n,S,
      Measure.map_map hUm (hSm n)]
    exact Measure.map_id
  have hMarg (n : ℕ) : Q.map (fun x=>x.2 n)≪ν n⊗ₘ L n := by
    have h := congrArg (fun M : Measure ((X×H n)×(ℕ→Z n))=>M.map (fun x=>(x.1.2,x.2))) (hObs n)
    rw [Measure.map_map ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      ((measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))).prodMk
        (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd)))] at h
    rw [h]
    exact (hR n).2.2.1
  refine ⟨Q,inferInstance,hκP,hObs,hMarg,?_⟩
  apply ae_all_iff.2
  intro n
  exact ae_of_ae_map ((measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))).prodMk
    (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))).aemeasurable ((hObs n).symm ▸ (hR n).2.2.2)

end IGBlueprint.Lib.N28_2
