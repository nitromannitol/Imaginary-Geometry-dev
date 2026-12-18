import IGBlueprint.Lib.N24_4Skew
import IGBlueprint.Lib.N24_4

/-! Extend the moving cylinder to the entire future observation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem mix_two_cuts {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ s t : ℝ) {d : ℝ} (hd : 0 < d)
    {A : Set EntranceSample} (hA : MeasurableSet[phasePastSpace q ρ μ s] A)
    {U : Set EntranceSample} (hU : MeasurableSet[observed (phaseFuture q ρ μ t)] U) :
    let P := (W.prod W).prod circleAngleLaw
    Tendsto (corr P (shiftEntranceSample q ρ μ d) A U)
      atTop (𝓝 (P.real A * P.real U)) := by
  intro P
  have := circleAngleLaw_probability
  have he := congrArg (MeasurableSpace.comap (phaseFuture q ρ μ t))
    (generateFrom_prod (α := AddCircle fullTurn) (β := ℝ≥0 → ℝ)).symm
  rw [MeasurableSpace.comap_generateFrom] at he
  refine extend_right (measurable_shiftEntranceSample q ρ μ d)
    (map_shiftEntranceSample_eq hB hW q ρ μ d) (measurable_phaseFuture _ _ _ _).comap_le
    he (isPiSystem_prod.comap _) (phasePastSpace_le _ _ _ _ _ hA) ?_ hU
  rintro _ ⟨_,⟨B,hD,C,hC,rfl⟩,rfl⟩
  exact skew_rectangle hB hW hq hρ μ s t hd hA hD hC

end IGBlueprint.Lib.N24_4
