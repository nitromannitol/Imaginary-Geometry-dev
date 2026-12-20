import IGBlueprint.Lib.N22_1GivenWeight
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Weighting an arbitrary source by a density of one observed marginal
has exactly the corresponding weighted marginal. -/
theorem map_withDensity_read {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {H : Ω→X} (hH : Measurable H)
    {d : X→ℝ≥0∞} (hd : Measurable d) :
    (P.withDensity (d∘H)).map H=(P.map H).withDensity d := by
  ext A hA
  rw [Measure.map_apply hH hA,withDensity_apply _ (hH hA),withDensity_apply _ hA,
    setLIntegral_map hA hd hH]
  rfl

/-- The Radon-Nikodym tilt of the original source by a probability
observation marginal is a probability measure on the original source. -/
theorem tilt_to_observation {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {H : Ω→X} (hH : Measurable H)
    [SigmaFinite (P.map H)] {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : ν≪P.map H) :
    let d := ν.rnDeriv (P.map H)
    let Q := P.withDensity (d∘H)
    IsProbabilityMeasure Q ∧ Q.map H=ν ∧ Q≪P := by
  intro d Q
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hQ : Q.map H=ν := by
    rw [map_withDensity_read hH hd]
    exact Measure.withDensity_rnDeriv_eq _ _ hν
  have hprob : IsProbabilityMeasure (Q.map H) := hQ.symm ▸ inferInstance
  exact ⟨(Measure.isProbabilityMeasure_map_iff hH.aemeasurable).1 hprob,hQ,
    withDensity_absolutelyContinuous _ _⟩

end IGBlueprint.Lib.N22_1
