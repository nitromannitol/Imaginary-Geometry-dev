import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N21_2CutCoupling
import Mathlib.Probability.Kernel.Composition.WithDensity

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A sigma-finite retained field observation admits an actual
common path-code kernel. -/
theorem exists_retained_kernel {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure (X×Y)) [SigmaFinite (μ.map Prod.fst)] :
    ∃ K : Kernel X Y,∃ _ : IsMarkovKernel K, μ=μ.map Prod.fst ⊗ₘ K := by
  obtain ⟨K,hK,hGiven⟩ := N22_1.exists_sigmaFinite_given
    (P:=μ) (H:=Prod.fst) (F:=Prod.snd) measurable_fst measurable_snd
  letI := hK
  have hμ := N22_1.given_sigmaFinite_pair measurable_fst measurable_snd hGiven
  change μ.map id=μ.map Prod.fst ⊗ₘ K at hμ
  rw [Measure.map_id] at hμ
  exact ⟨K,hK,hμ⟩

/-- Changing the field law by a density of the retained field
preserves this exact conditional path kernel in each new experiment. -/
theorem given_retained_tilt {X Y Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Ω] (μ : Measure (X×Y)) [SigmaFinite (μ.map Prod.fst)]
    (K : Kernel X Y) [IsMarkovKernel K] (hμ : μ=μ.map Prod.fst ⊗ₘ K)
    (P : Measure Ω) [IsFiniteMeasure P] (F : Ω→X) (R : Ω→Y)
    (hF : Measurable F) (hR : Measurable R) (d : X→ℝ≥0∞) (hd : Measurable d)
    (hP : P.map (fun x=>(F x,R x))=μ.withDensity (d∘Prod.fst)) : Given P F R K := by
  have hJoint : P.map (fun x=>(F x,R x))=(μ.map Prod.fst).withDensity d ⊗ₘ K := by
    rw [hP,←Measure.withDensity_compProd hd,←hμ]
  have hFmap : P.map F=(μ.map Prod.fst).withDensity d := by
    rw [←Measure.map_map measurable_fst (hF.prodMk hR),hJoint,Measure.fst_compProd]
  exact N21_2.given_of_compProd_ae hF.aemeasurable hR.aemeasurable K (hFmap.symm ▸ hJoint)

end IGBlueprint.Lib.N28_2
