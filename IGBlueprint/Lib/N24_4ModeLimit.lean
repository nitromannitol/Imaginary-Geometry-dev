import IGBlueprint.Lib.N24_4Mode
import IGBlueprint.Lib.N20_0SampleShift

/-! Decay of every nonzero angular frequency against past observables. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

variable {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
include hB

theorem phase_marginal (hW : ∀ᵐ f ∂W, f.1 0 = 0) (q ρ μ s : ℝ) :
    ((W.prod W).prod circleAngleLaw).map (fun p => (phasePast q ρ μ s p).2) = circleAngleLaw := by
  have he : (fun p => (phasePast q ρ μ s p).2) =
      Prod.snd ∘ shiftEntranceSample q ρ μ s := rfl
  rw [he,← Measure.map_map measurable_snd (measurable_shiftEntranceSample q ρ μ s),
    map_shiftEntranceSample_eq hB hW]
  have := circleAngleLaw_probability
  rw [Measure.map_snd_prod,measure_univ,one_smul]

include hq hρ in
theorem phase_mode_vanishes (μ s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (F : (ℝ → ℝ) × AddCircle fullTurn → ℂ) (hF : Measurable F) :
    Tendsto (fun u : ℝ≥0 => ∫ p, F (phasePast q ρ μ s p) *
      fourier k (phasePast q ρ μ (s+u) p).2 ∂(W.prod W).prod circleAngleLaw) atTop (𝓝 0) := by
  let a := -(k : ℝ)*(2/(ρ+2))*Real.sqrt q
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk))
    (div_ne_zero two_ne_zero (by linarith))) (Real.sqrt_pos.2 hq).ne'
  have hn : -(a^2/2) < 0 := by exact neg_lt_zero.mpr (by positivity)
  have ht : Tendsto (fun u : ℝ≥0 => -(u : ℝ)*a^2/2) atTop atBot := by
    have ht := (NNReal.tendsto_coe_atTop.2 (tendsto_id (α := ℝ≥0))).const_mul_atTop_of_neg hn
    exact ht.congr fun u => by simp only [id_eq]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [phase_mode_covariance hB q ρ μ s _ k F hF]
  simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul
    ‖∫ p, F (phasePast q ρ μ s p) * fourier k (phasePast q ρ μ s p).2
      ∂(W.prod W).prod circleAngleLaw‖

end IGBlueprint.Lib.N24_4
