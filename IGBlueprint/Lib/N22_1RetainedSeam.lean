import IGBlueprint.Lib.N22_1SeamRetained
import IGBlueprint.Lib.N22_1SeamDensityRead

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Lift the two-collar seam identity to the actual retained field.
The retained Radon--Nikodym weight has been identified with the
outer collar weight on this conditional sample by disintegration. -/
theorem retained_seam_weight_of_pair {A X Y : Type}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {W P WK PK : Measure A} {H : A→X×Y} (hH : Measurable H)
    (K : Kernel Y A) [IsMarkovKernel K]
    (hWK : Given WK (Prod.snd∘H) id K) (hPK : Given PK (Prod.snd∘H) id K)
    {c : ℝ≥0∞}
    (hSeam : (WK.map H).withDensity
      (((P.map (Prod.snd∘H)).rnDeriv (W.map (Prod.snd∘H)))∘Prod.snd)=c • PK.map H)
    (hRN : P.rnDeriv W=ᵐ[WK] ((P.map (Prod.snd∘H)).rnDeriv (W.map (Prod.snd∘H)))∘Prod.snd∘H) :
    WK.withDensity (P.rnDeriv W)=c • PK := by
  let δ := (P.map (Prod.snd∘H)).rnDeriv (W.map (Prod.snd∘H))
  have hδ : Measurable δ := Measure.measurable_rnDeriv _ _
  have hObs := congrArg (fun M : Measure (X×Y)=>M.map Prod.snd) hSeam
  rw [map_withDensity_read measurable_snd hδ,Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd hH,Measure.map_map measurable_snd hH] at hObs
  have h := seam_retained_weight (measurable_snd.comp hH) K hWK hPK hδ c hObs
  exact (withDensity_congr_ae hRN).trans h

end IGBlueprint.Lib.N22_1
