import IGBlueprint.Lib.N21_1PairConditionalRestart
import IGBlueprint.Lib.N22_1GivenWeight
import IGBlueprint.Lib.N22_1TiltMarginal
import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Equality of tilted observation marginals lifts to the complete
retained field whenever its conditional kernel is shared. This permits
the seam ratio to be verified only on the two collars. -/
theorem seam_retained_weight {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {W P : Measure X} {H : X→Y} (hH : Measurable H)
    (K : Kernel Y X) [IsMarkovKernel K] (hW : Given W H id K) (hP : Given P H id K)
    {d : Y→ℝ≥0∞} (hd : Measurable d) (c : ℝ≥0∞)
    (hObs : (W.map H).withDensity d=c • P.map H) :
    W.withDensity (d∘H)=c • P := by
  let Q := W.withDensity (d∘H)
  have hQ := given_weight_observation hH measurable_id K hW hd
  have hQmap : Q.map H=(c • P).map H := by
    rw [map_withDensity_read hH hd,hObs,Measure.map_smul _ hH.aemeasurable]
  have hP' := N21_1Pair.given_smul hP c
  ext B hB
  have h₁ := hQ.2.2.2.2 univ B MeasurableSet.univ hB
  have h₂ := hP'.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,id_eq,preimage_univ,Measure.restrict_univ] at h₁ h₂
  change Q B=∫⁻ x,K (H x) B∂Q at h₁
  change (c • P) B=∫⁻ x,K (H x) B∂(c • P) at h₂
  change Q B=(c • P) B
  rw [h₁,h₂,←lintegral_map (K.measurable_coe hB) hH,
    ←lintegral_map (K.measurable_coe hB) hH,hQmap]

end IGBlueprint.Lib.N22_1
