import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N28_2DependentArray

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N22_1

/-- A countable fixed prescribed helper list has a positive
conditional covering probability whenever its genuine sampled
helpers almost surely cover the selected directed subarc. This
uses no area selection of new seeds. The observation may include
the receiver and the field, and coverage may depend on both. -/
theorem fixed_label_positive {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {Z : ℕ→Type*} [∀ i,MeasurableSpace (Z i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→X} (hA : Measurable A)
    (F : (i : ℕ)→Ω→Z i) (hF : ∀ i,Measurable (F i))
    (K : (i : ℕ)→Kernel X (Z i)) [∀ i,IsMarkovKernel (K i)]
    (hK : ∀ i,Given P A (F i) (K i))
    (D : (i : ℕ)→Set (X×Z i)) (hD : ∀ i,MeasurableSet (D i))
    {E : Set X} (hE : MeasurableSet E)
    (hCover : ∀ᵐ x∂P,A x∈E→∃ i,(A x,F i x)∈D i) :
    ∀ᵐ y∂P.map A,y∈E→∃ i,0<K i y (Prod.mk y ⁻¹' D i) := by
  classical
  let μ := P.map A
  let p (i : ℕ) (x : X) := K i x (Prod.mk x ⁻¹' D i)
  have hp (i : ℕ) : Measurable (p i) := Kernel.measurable_kernel_prodMk_left (hD i)
  let N := E ∩ ⋂ i,{x | p i x=0}
  have hNm : MeasurableSet N := hE.inter (MeasurableSet.iInter fun i=>measurableSet_eq_fun (hp i) measurable_const)
  have hNull (i : ℕ) : P {x | A x∈N ∧ (A x,F i x)∈D i}=0 := by
    let S : Set (X×Z i) := {z | z.1∈N ∧ z∈D i}
    have hS : MeasurableSet S := (measurable_fst hNm).inter (hD i)
    have hJoint := given_sigmaFinite_pair hA (hF i) (hK i)
    have he : P {x | A x∈N ∧ (A x,F i x)∈D i} =
        (P.map (fun x=>(A x,F i x))) S := (Measure.map_apply (hA.prodMk (hF i)) hS).symm
    rw [he,hJoint,Measure.compProd_apply hS]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro y
    by_cases hy : y∈N
    · have he' : Prod.mk y ⁻¹' S=Prod.mk y ⁻¹' D i := by ext z;simp [S,hy]
      rw [he']
      exact mem_iInter.1 hy.2 i
    · have he' : Prod.mk y ⁻¹' S=∅ := by ext z;simp [S,hy]
      rw [he',measure_empty]
  have hNo : ∀ᵐ x∂P,∀ i,¬(A x∈N ∧ (A x,F i x)∈D i) :=
    ae_all_iff.2 fun i=>ae_iff.2 (by simpa using hNull i)
  have hN0 : μ N=0 := by
    rw [Measure.map_apply hA hNm]
    have he : ∀ᵐ x∂P,A x∉N := by
      filter_upwards [hCover,hNo] with x hx hnx
      intro hN
      obtain ⟨i,hi⟩ := hx hN.1
      exact hnx i ⟨hN,hi⟩
    simpa using ae_iff.1 he
  have hGood : ∀ᵐ y∂μ,y∉N := ae_iff.2 (by simpa using hN0)
  filter_upwards [hGood] with y hy hyE
  by_contra! h
  exact hy ⟨hyE,mem_iInter.2 fun i=>le_antisymm (h i) bot_le⟩

end IGBlueprint.Lib.N28_2
