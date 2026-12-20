import IGBlueprint.Lib.N24_4PhaseSpan

/-! Mixing of the angular coordinate against every measurable past event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem mix_phase_event {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ s : ℝ)
    {A : Set EntranceSample} (hA : MeasurableSet[phasePastSpace q ρ μ s] A)
    {B : Set (AddCircle fullTurn)} (hD : MeasurableSet B) :
    let P := (W.prod W).prod circleAngleLaw
    Tendsto (fun u : ℝ≥0 => P.real (A ∩ {p | (phasePast q ρ μ (s+u) p).2 ∈ B}))
      atTop (𝓝 (P.real A * circleAngleLaw.real B)) := by
  intro P
  have := circleAngleLaw_probability
  have hA' := phasePastSpace_le q ρ μ s _ hA
  let G := fun (u : ℝ≥0) (p : EntranceSample) => (phasePast q ρ μ (s+u) p).2
  have hg (u : ℝ≥0) : MeasurePreserving (G u) P circleAngleLaw :=
    ⟨(measurable_phasePast q ρ μ (s+u)).snd,phase_marginal hB hW _ _ _ _⟩
  refine angular_event hg hA' (fun k => ?_) hD
  obtain ⟨D,hD',he⟩ := hA
  let F := D.indicator (fun _ => (1 : ℂ))
  have hF : Measurable F := measurable_const.indicator hD'
  have hf (g : EntranceSample → ℂ) :
      (∫ p, F (phasePast q ρ μ s p) * g p ∂P) = ∫ p in A, g p ∂P := by
    rw [← integral_indicator hA']
    apply integral_congr_ae
    filter_upwards with p
    rw [← he]
    by_cases hp : phasePast q ρ μ s p ∈ D
    · simp [F,hp]
    · simp [F,hp]
  have h₁ : (∫ p, F (phasePast q ρ μ s p) ∂P) = (P.real A : ℂ) := by
    simpa using hf (fun _ => 1)
  have ht := mix_phase_mode hB hW hq hρ μ s F hF k
  dsimp only at ht
  have hid (u : ℝ≥0) := hf (fun p => fourier k (phasePast q ρ μ (s+u) p).2)
  simp only [P] at hid h₁
  simp only [hid,h₁] at ht
  exact ht

end IGBlueprint.Lib.N24_4
