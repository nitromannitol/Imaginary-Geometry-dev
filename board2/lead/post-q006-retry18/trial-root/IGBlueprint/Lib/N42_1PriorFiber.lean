import IGBlueprint.Lib.N42_1KernelMap
import IGBlueprint.Lib.N42_1GaussianKernel
import IGBlueprint.Lib.N42_1HalfplaneCov
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.AeFactor

/-! The old ambient conditional Gaussian law is the actual underlying
field kernel. Its active marginal is identified on the old live branch
by the same measurable replay map and exact conditional word law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1PriorFiber
open N42_1KernelMap N42_1GaussianKernel N42_1HalfplaneCov N21_2

/-- A Markov version of a given law is uniquely identified even if the
second family is supplied only almost surely measurably. -/
theorem given_kernel_eq_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {R : Ω→X} {F : Ω→Y}
    {K : Kernel X Y} [IsMarkovKernel K] {L : X→Measure Y}
    (hK : Given P R F K) (hL : Given P R F L) : K=ᵐ[P.map R] L := by
  obtain ⟨K₀,hK₀,hK₀e,hPair⟩ := N1_1.map_pair_eq_compProd hK
  obtain ⟨L₀,hL₀,hL₀e,hPair'⟩ := N1_1.map_pair_eq_compProd hL
  letI := hK₀
  letI := hL₀
  have h : (P.map R) ⊗ₘ K=(P.map R) ⊗ₘ L₀ := by
    rw [←Measure.compProd_congr hK₀e,←hPair,hPair']
  exact (Kernel.ae_eq_of_compProd_eq h).trans hL₀e

/-- The live marginal of the old ambient field kernel is the actual
normalized word kernel used for the following launch. -/
theorem active_marginal {X : Type} [MeasurableSpace X]
    {P : Measure HField} [IsProbabilityMeasure P] {R : HField→X} (hR : Measurable R)
    {T : X×HField→HField} (hT : Measurable T) {S : Set X} (hS : MeasurableSet S)
    {L : X→Measure HField}
    (hGiven : Given (P.restrict (R ⁻¹' S)) R (fun g=>T (R g,g)) L) :
    ∀ᵐ r∂P.map R,r∈S → ((condDistrib id R P) r).map (fun g=>T (r,g))=L r := by
  let K := condDistrib id R P
  let Q := P.restrict (R ⁻¹' S)
  let η : Kernel X HField := Kernel.map (Kernel.deterministic id measurable_id ×ₖ K) T
  haveI : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hT
  have hη (r : X) : η r=(K r).map (fun g=>T (r,g)) := by
    rw [show η=Kernel.map (Kernel.deterministic id measurable_id ×ₖ K) T from rfl,
      Kernel.map_apply _ hT,Kernel.prod_apply,Kernel.deterministic_apply,
      Measure.dirac_prod,Measure.map_map hT measurable_prodMk_left]
    rfl
  have hK : Given P R id K := given_condDistrib hR.aemeasurable measurable_id.aemeasurable
  have hQ := given_restrict_record hK hS
  have hηQ := given_map_parameter hQ hT (ae_of_all _ fun r=>(hη r).symm)
  have hEq := given_kernel_eq_ae hηQ hGiven
  have hMap : Q.map R=(P.map R).restrict S := by rw [Measure.restrict_map hR hS]
  rw [hMap] at hEq
  have hE : ∀ᵐ r∂P.map R,r∈S→η r=L r := (ae_restrict_iff' hS).1 hEq
  filter_upwards [hE] with r hr hs
  rw [←hη]
  exact hr hs

end IGBlueprint.Lib.N42_1PriorFiber

#print axioms IGBlueprint.Lib.N42_1PriorFiber.given_kernel_eq_ae
#print axioms IGBlueprint.Lib.N42_1PriorFiber.active_marginal
