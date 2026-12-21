import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A measurable record-dependent observation which is dominated in
almost every stopped fiber by one of countably many fixed reference
laws is dominated on each corresponding label event in the original
experiment. The observation map and selected reference label are
chosen from the stopped record before the future is sampled. -/
theorem conditional_record_read {Ω X Y Z ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace Z]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω→X} {G : Ω→Y}
    {K : X→Measure Y} (hK : Given P F G K)
    (T : X×Y→Z) (hT : Measurable T)
    (ι₀ : X→ι) (hι : Measurable ι₀) {D : Set X} (hD : MeasurableSet D)
    (μ : ι→Measure Z)
    (hAC : ∀ᵐ x∂P.map F,x∈D → (K x).map (fun y=>T (x,y))≪μ (ι₀ x)) :
    ∀ i : ι,
      (P.restrict {ω | F ω∈D ∧ ι₀ (F ω)=i}).map (fun ω=>T (F ω,G ω))≪μ i ∧
      AEMeasurable (fun ω=>T (F ω,G ω))
        (P.restrict {ω | F ω∈D ∧ ι₀ (F ω)=i}) := by
  obtain ⟨κ,hκ,hκK,hjoint⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  intro i
  let A := D∩ι₀ ⁻¹' {i}
  have hA : MeasurableSet A := hD.inter (hι (measurableSet_singleton i))
  have hPFG := hK.1.prodMk hK.2.1
  have hObs := hT.comp_aemeasurable hPFG
  have hAObs : AEMeasurable (fun ω=>T (F ω,G ω)) (P.restrict (F ⁻¹' A)) := hObs.restrict
  refine ⟨?_,hAObs⟩
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hB0
  let S := {z : X×Y | z.1∈A ∧ T z∈B}
  have hS : MeasurableSet S := (measurable_fst hA).inter (hT hB)
  have he : (P.restrict (F ⁻¹' A)).map (fun ω=>T (F ω,G ω)) B =
      (P.map (fun ω=>(F ω,G ω))) S := by
    rw [Measure.map_apply_of_aemeasurable hAObs hB,Measure.map_apply_of_aemeasurable hPFG hS]
    rw [Measure.restrict_apply₀ ((hAObs.nullMeasurableSet_preimage hB))]
    congr 1
    ext ω
    simp [S,and_comm]
  rw [he,hjoint,Measure.compProd_apply hS]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hAC,hκK] with x hx hxκ
  by_cases hxA : x∈A
  · have hAC' := hx hxA.1
    rw [show ι₀ x=i from hxA.2] at hAC'
    have hsec : Prod.mk x ⁻¹' S=(fun y=>T (x,y)) ⁻¹' B := by ext y;simp [S,hxA]
    rw [hsec,hxκ,←Measure.map_apply (hT.comp measurable_prodMk_left) hB]
    exact hAC' hB0
  · rw [show Prod.mk x ⁻¹' S=∅ by ext y;simp [S,hxA],measure_empty]

/-- A jointly Borel varying full-reference test can depend on the
entire stopped record. Fiberwise fullness suffices, so a prescribed
physical seed list transported through the record chart is allowed. -/
theorem ae_conditional_record_test {Ω X Y Z ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω→X} {G : Ω→Y}
    {K : X→Measure Y} (hK : Given P F G K)
    (T : X×Y→Z) (hT : Measurable T) (label : X→ι)
    {D : Set X} (hD : MeasurableSet D) (μ : ι→Measure Z)
    (hAC : ∀ᵐ a∂P.map F,a∈D → (K a).map (fun y=>T (a,y))≪μ (label a))
    {B : Set (X×Z)} (hB : MeasurableSet B)
    (hFull : ∀ᵐ a∂P.map F,a∈D → ∀ᵐ z∂μ (label a),(a,z)∈B) :
    ∀ᵐ ω∂P,F ω∈D → (F ω,T (F ω,G ω))∈B := by
  let E : Set (X×Y) := {z | z.1∈D → (z.1,T z)∈B}
  have hE : MeasurableSet E := by
    rw [show E=(Prod.fst ⁻¹' D)ᶜ∪(fun z : X×Y=>(z.1,T z)) ⁻¹' B by
      ext z;simp [E,imp_iff_not_or]]
    exact (measurable_fst hD).compl.union ((measurable_fst.prodMk hT) hB)
  apply N1_1.ae_of_given hK hE
  filter_upwards [hAC,hFull] with a ha hb
  by_cases hd : a∈D
  · have h := ae_of_ae_map (hT.comp measurable_prodMk_left).aemeasurable ((ha hd).ae_le (hb hd))
    exact h.mono fun y hy=>fun _=>hy
  · exact ae_of_all _ fun _ h=>False.elim (hd h)

end IGBlueprint.Lib.N28_2
