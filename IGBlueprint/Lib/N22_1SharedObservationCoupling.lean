import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.N22_1GivenResampleMarginal
import IGBlueprint.Lib.N22_1ResampleRetainsObservation

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Couple exact sigma-finite laws over a shared standard Borel
observation, retaining both full marginals. -/
theorem shared_observation_coupling {Ω Ξ H : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace H] [MeasurableEq H]
    [StandardBorelSpace Ξ] [Nonempty Ξ]
    {P : Measure Ω} [SigmaFinite P] {Q : Measure Ξ}
    {A : Ω→H} {B : Ξ→H} (hA : Measurable A) (hB : Measurable B)
    [SigmaFinite (Q.map B)] (hLaw : P.map A=Q.map B) :
    ∃ R : Measure (Ω×Ξ),R.map Prod.fst=P ∧ R.map Prod.snd=Q ∧
      ∀ᵐ z∂R,A z.1=B z.2 := by
  obtain ⟨K,hK,hGiven⟩ := exists_sigmaFinite_given (P:=Q) hB measurable_id
  letI := hK
  let R := P ⊗ₘ K.comap A hA
  exact ⟨R,Measure.fst_compProd _ _,given_resample_marginal hA hB K hGiven hLaw,
    (resample_retains_observation hA hB hLaw K hGiven).mono fun _ h=>h.symm⟩

end IGBlueprint.Lib.N22_1
