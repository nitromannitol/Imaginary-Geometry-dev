import IGBlueprint.Lib.N22_1GivenSigmaPull
import IGBlueprint.Lib.N21_2GivenRecode

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- Pull a given law through a measurable sample map, allowing
the originally specified observations themselves to have only
almost-everywhere measurable versions. -/
theorem given_pull_ae {Ω Z X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {I : Ω→Z} (hI : Measurable I)
    {H : Z→X} {F : Z→Y} (K : Kernel X Y) [IsMarkovKernel K] (hK : Given (P.map I) H F K) :
    Given P (H∘I) (F∘I) K := by
  let H' := hK.1.mk H
  let F' := hK.2.1.mk F
  have hHm := hK.1.measurable_mk
  have hFm := hK.2.1.measurable_mk
  have hK' : Given (P.map I) H' F' K := RMk.given_congr hK hK.1.ae_eq_mk hK.2.1.ae_eq_mk
  have h := given_sigmaFinite_pull hI hHm hFm K hK'
  exact RMk.given_congr h (ae_of_ae_map hI.aemeasurable hK.1.ae_eq_mk).symm
    (ae_of_ae_map hI.aemeasurable hK.2.1.ae_eq_mk).symm

end IGBlueprint.Lib.N22_1
