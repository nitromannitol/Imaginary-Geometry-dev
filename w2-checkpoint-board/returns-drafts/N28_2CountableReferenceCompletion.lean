import IGBlueprint.Lib.N28_2DependentArray
import IGBlueprint.Lib.N28_2HelperCoupling
import IGBlueprint.Lib.N21_2AeDescendPred

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- Complete every countably prescribed retained field into a full
ordinary reference array on its own larger proper window, all on
one probability space retaining the original experiment. Each
complete array is dominated by its actual reference law; the
exact retained-field equalities hold simultaneously. -/
theorem complete_countable_reference_reads {X : Type*} [MeasurableSpace X]
    {A Z : ℕ→Type*} [∀ n,MeasurableSpace (A n)] [∀ n,MeasurableEq (A n)]
    [∀ n,MeasurableSpace (Z n)] [∀ n,StandardBorelSpace (Z n)] [∀ n,Nonempty (Z n)]
    (P : Measure X) [IsProbabilityMeasure P] (μ : (n : ℕ)→Measure (Z n))
    [∀ n,IsProbabilityMeasure (μ n)] (F : (n : ℕ)→X→A n) (G : (n : ℕ)→Z n→A n)
    (hF : ∀ n,Measurable (F n)) (hG : ∀ n,Measurable (G n))
    (hAC : ∀ n,P.map (F n)≪(μ n).map (G n)) :
    ∃ Q : Measure (X×((n : ℕ)→Z n)),IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧
      (∀ n,Q.map (fun x=>x.2 n)≪μ n) ∧
      ∀ᵐ x∂Q,∀ n,G n (x.2 n)=F n x.1 := by
  have hEach (n : ℕ) := lift_reference_ac (hF n) (hG n) (hAC n)
  choose L hL hLP hLμ hMatch using hEach
  letI := hL
  obtain ⟨κ,hκ,hκP,hκL⟩ := glue_countable_extensions P L hLP
  letI := hκ
  let Q := P⊗ₘ κ
  have hMarg (n : ℕ) : Q.map (fun x=>x.2 n)=(L n).map Prod.snd := by
    rw [←hκL n,Measure.map_map measurable_snd (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))]
  refine ⟨Q,inferInstance,hκP,fun n=>(hMarg n).symm ▸ hLμ n,?_⟩
  apply ae_all_iff.2
  intro n
  have h := ae_of_ae_map (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)).aemeasurable
    ((hκL n).symm ▸ hMatch n)
  exact h

end IGBlueprint.Lib.N28_2
