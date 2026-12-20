import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2GivenRecode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib

theorem given_restrict_record {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K : Kernel X Y} [IsMarkovKernel K] (h : Given Q Z F K)
    {A₀ : Set X} (hA₀ : MeasurableSet A₀) :
    Given (Q.restrict (Z ⁻¹' A₀)) Z F K := by
  obtain ⟨h1,h2,_,_,h5⟩ := h
  refine ⟨h1.restrict,h2.restrict,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,fun A B hA hB=>?_⟩
  have hE := h1.nullMeasurableSet_preimage hA₀
  have hZA := (h1.restrict (s:=Z ⁻¹' A₀)).nullMeasurableSet_preimage hA
  rw [Measure.restrict_apply₀' hE,Measure.restrict_restrict₀ hZA]
  have e1 : {ω | Z ω∈A ∧ F ω∈B}∩Z ⁻¹' A₀={ω | Z ω∈ A∩A₀ ∧ F ω∈B} := by
    ext ω; simp only [mem_inter_iff,mem_setOf_eq,mem_preimage];tauto
  rw [e1,h5 _ B (hA.inter hA₀) hB]
  rfl

/-- Conditional rectangles on an increasing covering family extend
to the whole probability space, with a.e. measurable observations. -/
theorem given_exhaust {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ→Set Ω} (hE : Monotone E) (hU : (⋃ n,E n)=univ)
    {Z : Ω→X} {F : Ω→Y} {K : Kernel X Y} [IsMarkovKernel K]
    (h : ∀ n,Given (P.restrict (E n)) Z F K) : Given P Z F K := by
  have hmZ : AEMeasurable Z P := by rw [← Measure.restrict_univ (μ:=P),← hU,aemeasurable_iUnion_iff];exact fun n=>(h n).1
  have hmF : AEMeasurable F P := by rw [← Measure.restrict_univ (μ:=P),← hU,aemeasurable_iUnion_iff];exact fun n=>(h n).2.1
  let Z' := hmZ.mk Z
  let F' := hmF.mk F
  have hZm : Measurable Z' := hmZ.measurable_mk
  have hFm : Measurable F' := hmF.measurable_mk
  have h' (n : ℕ) : Given (P.restrict (E n)) Z' F' K :=
    RMk.given_congr (h n) (ae_restrict_of_ae hmZ.ae_eq_mk) (ae_restrict_of_ae hmF.ae_eq_mk)
  apply RMk.given_congr (F:=Z') (G:=F') ?_ hmZ.ae_eq_mk.symm hmF.ae_eq_mk.symm
  refine ⟨hZm.aemeasurable,hFm.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,fun A B hA hB=>?_⟩
  have hd := hE.directed_le
  have hs : MeasurableSet {ω | Z' ω∈ A ∧ F' ω∈B} := (hZm hA).inter (hFm hB)
  let f (ω : Ω) := K (Z' ω) B
  have hInt (ν : Measure Ω) : ∫⁻ ω in Z' ⁻¹' A,f ω ∂ν=ν.withDensity f (Z' ⁻¹' A) := (withDensity_apply _ (hZm hA)).symm
  have hRest (n : ℕ) : (P.restrict (E n)).withDensity f (Z' ⁻¹' A)= (P.withDensity f).restrict (E n) (Z' ⁻¹' A) := by
    rw [Measure.restrict_apply (hZm hA),withDensity_apply' _ _,Measure.restrict_restrict (hZm hA),withDensity_apply' _ _]
  conv_lhs => rw [← Measure.restrict_univ (μ:=P),← hU,Measure.restrict_iUnion_apply_eq_iSup hd hs]
  rw [hInt]
  conv_rhs => rw [← Measure.restrict_univ (μ:=P.withDensity f),← hU,Measure.restrict_iUnion_apply_eq_iSup hd (hZm hA)]
  refine iSup_congr fun n=>?_
  rw [(h' n).2.2.2.2 A B hA hB,hInt,hRest]

end IGBlueprint.Lib.N21_2
