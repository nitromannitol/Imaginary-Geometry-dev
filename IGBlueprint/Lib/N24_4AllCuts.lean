import IGBlueprint.Lib.N24_4FutureClass
import IGBlueprint.Lib.N24_4Later

/-! A directed union of observations suffices on each side. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem mix_all_cuts {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ : ℝ) {d : ℝ} (hd : 0 < d)
    {A : Set EntranceSample} (hA : MeasurableSet[⨆ s, phasePastSpace q ρ μ s] A)
    {U : Set EntranceSample} (hU : MeasurableSet[⨆ t, observed (phaseFuture q ρ μ t)] U) :
    let P := (W.prod W).prod circleAngleLaw
    Tendsto (corr P (shiftEntranceSample q ρ μ d) A U)
      atTop (𝓝 (P.real A * P.real U)) := by
  intro P
  have := circleAngleLaw_probability
  let L := phasePastSpace q ρ μ
  let R := fun t => observed (phaseFuture q ρ μ t)
  have hl : (⨆ s, L s) ≤ (inferInstance : MeasurableSpace EntranceSample) :=
    iSup_le (phasePastSpace_le q ρ μ)
  have hr : (⨆ t, R t) ≤ (inferInstance : MeasurableSpace EntranceSample) :=
    iSup_le fun t => (measurable_phaseFuture q ρ μ t).comap_le
  have pi (S : ℝ → MeasurableSpace EntranceSample) (h : Directed (· ≤ ·) S) :
      IsPiSystem (⋃ t, {V | MeasurableSet[S t] V}) := by
    refine isPiSystem_iUnion_of_directed_le _ (fun _ _ hb _ hc _ => hb.inter hc) ?_
    intro s t
    obtain ⟨r,h₁,h₂⟩ := h s t
    exact ⟨r,fun _ hb => h₁ _ hb,fun _ hc => h₂ _ hc⟩
  have ht := measurable_shiftEntranceSample q ρ μ d
  have hp := map_shiftEntranceSample_eq hB hW q ρ μ d
  refine extend_left ht hp hl (MeasurableSpace.generateFrom_iUnion_measurableSet L).symm
    (pi L (phasePastSpace_mono q ρ μ).directed_le) (hr U hU) ?_ hA
  intro C hC
  obtain ⟨s,hs⟩ := mem_iUnion.mp hC
  refine extend_right ht hp hr (MeasurableSpace.generateFrom_iUnion_measurableSet R).symm
    (pi R (fun t u => ⟨min t u,later_le q ρ μ (min_le_left _ _),
      later_le q ρ μ (min_le_right _ _)⟩)) (phasePastSpace_le q ρ μ s C hs) ?_ hU
  intro D hD
  obtain ⟨t,ht⟩ := mem_iUnion.mp hD
  exact mix_two_cuts hB hW hq hρ μ s t hd hs ht

end IGBlueprint.Lib.N24_4
