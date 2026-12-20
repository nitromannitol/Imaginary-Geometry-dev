import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2GivenMix
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.CompProdEqIff

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

theorem given_condDistrib {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {H : Ω→X} {F : Ω→Y} (hH : AEMeasurable H P) (hF : AEMeasurable F P) :
    Given P H F (condDistrib F H P) :=
  given_of_compProd_ae hH hF _ (compProd_map_condDistrib hH hF).symm

theorem given_kernel_unique {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {H : Ω→X} {F : Ω→Y} {K K' : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel K']
    (h : Given P H F K) (h' : Given P H F K') :
    ∀ᵐ x∂P,K (H x)=K' (H x) := by
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd h
  obtain ⟨κ',hκ',hκK',hFG'⟩ := N1_1.map_pair_eq_compProd h'
  letI := hκ
  letI := hκ'
  have he : P.map H ⊗ₘ K=P.map H ⊗ₘ K' := by
    rw [← Measure.compProd_congr hκK,← Measure.compProd_congr hκK',← hFG,← hFG']
  have hm : IsFiniteMeasure (P.map H) := inferInstance
  exact ae_of_ae_map h.1 (Kernel.ae_eq_of_compProd_eq he)

end IGBlueprint.Lib.N21_2
