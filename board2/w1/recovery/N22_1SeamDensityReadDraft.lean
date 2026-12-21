import IGBlueprint.Lib.N22_1SeamDensity
import IGBlueprint.Lib.N22_1TiltMarginal

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- If the two retained-field laws have the same conditional interior
given the outer collar, their actual Radon--Nikodym density is the
collar density. Thus the candidate's retained-field weight is the
one used in the deterministic seam computation. -/
theorem retained_rnDeriv_of_shared_collar {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {W P : Measure X} [SigmaFinite W] [SigmaFinite P]
    {H : X→Y} (hH : Measurable H)
    [SigmaFinite (W.map H)] [SigmaFinite (P.map H)]
    (K : Kernel Y X) [IsMarkovKernel K]
    (hW : Given W H id K) (hP : Given P H id K) (hEq : Equivalent P W) :
    P.rnDeriv W=ᵐ[W] (P.map H).rnDeriv (W.map H)∘H := by
  have he := density_of_shared_collar hH K hW hP (hEq.1.map hH)
  have hRN := Measure.withDensity_rnDeriv_eq _ _ hEq.1
  exact (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv P W).aemeasurable
    ((Measure.measurable_rnDeriv (P.map H) (W.map H)).comp hH).aemeasurable).1
      (hRN.trans he)

end IGBlueprint.Lib.N22_1
