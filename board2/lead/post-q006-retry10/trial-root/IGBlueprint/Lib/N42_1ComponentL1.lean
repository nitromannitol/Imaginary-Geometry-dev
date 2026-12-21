import IGBlueprint.Lib.N42_1ComponentMoments

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ComponentExtend

open QuantumZipper N42_1ComponentCutoff N42_1CharLimit

set_option maxHeartbeats 6000000

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField) {O : Set ℂ}

/-- The test approximation error is exactly its centered difference, so the
Gaussian L¹ estimate applies directly to the actual scalar pairings. -/
theorem component_L1 (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ φ : HTest, P.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov O φ φ).toNNReal)
    (φ : HTest) (ψ : ℕ → HTest)
    (hlim : Tendsto (fun n => greenCov O (ψ n-φ) (ψ n-φ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ g : HField, ‖(g (ψ n)-M (ψ n))-(g φ-M φ)‖ ∂P) atTop (𝓝 0) := by
  have hL := centered_L1 (P:=P) (O:=O) M hO hOH h (φ:=fun n=>ψ n-φ) hlim
  apply hL.congr
  intro n
  apply integral_congr_ae
  apply ae_of_all
  intro g
  congr 1
  simp only [map_sub]
  ring

end IGBlueprint.Lib.N42_1ComponentExtend

#print axioms IGBlueprint.Lib.N42_1ComponentExtend.component_L1
