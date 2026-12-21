import IGBlueprint.Lib.N27_5FamilyKernel
import IGBlueprint.Lib.N27_5RecruitmentTransfer

/-! Conditional independence over the common regular field is used at
the level of the actual joint receiver-helper law. Vanishing kernel
probabilities on a receiver failure event imply that no chosen
helper can pass any listed test on that event. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5RecruitmentContradiction
open N27_5FamilyKernel

/-- Conditional zero on a receiver event transfers to the actual
independent family with its full original receiver coordinate. -/
theorem ae_no_helper_on_failure {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : ℕ→Kernel A X) [∀ i,IsMarkovKernel (K i)]
    (F : Set (A×X)) (hF : MeasurableSet F)
    (E : ℕ→ℕ→Set ((A×X)×X)) (hE : ∀ i n,MeasurableSet (E i n))
    (h0 : ∀ i≠0,∀ n,∀ᵐ y∂(μ ⊗ₘ K 0).restrict F,K i y.1 {x | (y,x)∈E i n}=0) :
    ∀ᵐ z∂μ ⊗ₘ productKernel K,(z.1,z.2 0)∈F→
      ∀ i≠0,∀ n,((z.1,z.2 0),z.2 i)∉E i n := by
  have hEach (i n : ℕ) : ∀ᵐ z∂μ ⊗ₘ productKernel K,
      (z.1,z.2 0)∈F→i≠0→((z.1,z.2 0),z.2 i)∉E i n := by
    by_cases hi : i=0
    · exact ae_of_all _ fun z h hne=>False.elim (hne hi)
    have hZ := (ae_restrict_iff' hF).1 (h0 i hi n)
    have hAE : ∀ᵐ y∂μ ⊗ₘ K 0,∀ᵐ x∂K i y.1,y∈F→(y,x)∉E i n := by
      filter_upwards [hZ] with y hy
      by_cases h : y∈F
      · have hz := hy h
        exact (ae_iff.2 (by simpa using hz)).mono (fun x hx _=>hx)
      · exact ae_of_all _ fun x hx=>False.elim (h hx)
    have hMeas : MeasurableSet {w : (A×X)×X | w.1∈F→w∉E i n} := by
      rw [show {w : (A×X)×X | w.1∈F→w∉E i n}=((Prod.fst ⁻¹' F)ᶜ ∪ (E i n)ᶜ) by
        ext w; simp [imp_iff_not_or]]
      exact (measurable_fst hF).compl.union (hE i n).compl
    have hJoint : ∀ᵐ w∂(μ ⊗ₘ K 0) ⊗ₘ (K i).comap Prod.fst measurable_fst,
        w.1∈F→w∉E i n := (Measure.ae_compProd_iff hMeas).2 hAE
    rw [←map_receiver_helper μ K hi] at hJoint
    have hObs : Measurable (fun z : A×(ℕ→X)=>((z.1,z.2 0),z.2 i)) :=
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (ae_of_ae_map hObs.aemeasurable hJoint).mono fun z hz hF _=>hz hF
  filter_upwards [ae_all_iff.2 fun i=>ae_all_iff.2 (hEach i)] with z hz hF i hi n
  exact hz i n hF hi

/-- The generic contradiction used with ShortHelpers: if every
eligible receiver on the failure event has a covering helper in the
same independent family, conditional zero forces the failure event
to have zero original receiver-field probability. -/
theorem failure_null_of_helpers {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : ℕ→Kernel A X) [∀ i,IsMarkovKernel (K i)]
    (F : Set (A×X)) (hF : MeasurableSet F)
    (E : ℕ→ℕ→Set ((A×X)×X)) (hE : ∀ i n,MeasurableSet (E i n))
    (h0 : ∀ i≠0,∀ n,∀ᵐ y∂(μ ⊗ₘ K 0).restrict F,K i y.1 {x | (y,x)∈E i n}=0)
    (hCover : ∀ᵐ z∂μ ⊗ₘ productKernel K,(z.1,z.2 0)∈F→
      ∃ i≠0,∃ n,((z.1,z.2 0),z.2 i)∈E i n) :
    (μ ⊗ₘ K 0) F=0 := by
  have hNone := ae_no_helper_on_failure μ K F hF E hE h0
  have hNull : ∀ᵐ z∂μ ⊗ₘ productKernel K,(z.1,z.2 0)∉F := by
    filter_upwards [hNone,hCover] with z hn hc hz
    obtain ⟨i,hi,n,he⟩ := hc hz
    exact hn hz i hi n he
  have hRead : Measurable (fun z : A×(ℕ→X)=>(z.1,z.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have h := (ae_map_iff hRead.aemeasurable hF.compl).2 hNull
  rw [map_coordinate_product μ K] at h
  simpa [ae_iff] using h

end IGBlueprint.Lib.N27_5RecruitmentContradiction

#print axioms IGBlueprint.Lib.N27_5RecruitmentContradiction.ae_no_helper_on_failure
#print axioms IGBlueprint.Lib.N27_5RecruitmentContradiction.failure_null_of_helpers
