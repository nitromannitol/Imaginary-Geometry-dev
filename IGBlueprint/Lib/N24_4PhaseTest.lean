import IGBlueprint.Lib.N24_4ModeLimit

/-! Center angular modes under the stationary phase distribution. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩
variable {W : Measure CPath} [IsProbabilityMeasure W]
  (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
  {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
include hB hW hq hρ

theorem mean_mode_zero (μ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    (∫ x, fourier k x ∂circleAngleLaw) = 0 := by
  have ht := phase_mode_vanishes hB hq hρ μ 0 hk (fun _ => 1) measurable_const
  simp only [one_mul] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds (x := ∫ x, fourier k x ∂circleAngleLaw))
    (ht.congr fun u => ?_)
  conv_rhs => rw [← phase_marginal hB hW q ρ μ (0+u)]
  exact (integral_map (measurable_phasePast q ρ μ (0+u)).snd.aemeasurable
    (fourier k).continuous.measurable.aestronglyMeasurable).symm

theorem mix_phase_mode (μ s : ℝ) (F : (ℝ → ℝ) × AddCircle fullTurn → ℂ)
    (hF : Measurable F) (k : ℤ) :
    let P := (W.prod W).prod circleAngleLaw
    Tendsto (fun u : ℝ≥0 => ∫ p, F (phasePast q ρ μ s p) *
      fourier k (phasePast q ρ μ (s+u) p).2 ∂P) atTop
      (𝓝 ((∫ p, F (phasePast q ρ μ s p) ∂P) * ∫ x, fourier k x ∂circleAngleLaw)) := by
  intro P
  have := circleAngleLaw_probability
  by_cases hk : k = 0
  · subst k
    simp only [fourier_zero,mul_one,integral_const,probReal_univ,one_smul]
    exact tendsto_const_nhds
  rw [mean_mode_zero hB hW hq hρ μ hk,mul_zero]
  exact phase_mode_vanishes hB hq hρ μ s hk F hF

end IGBlueprint.Lib.N24_4
