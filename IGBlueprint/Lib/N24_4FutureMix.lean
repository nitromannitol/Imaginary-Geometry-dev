import IGBlueprint.Lib.N24_4Future
import IGBlueprint.Lib.N24_4PhaseEvent

/-! Correlation against a cylinder at the moving future cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem mix_moving_cut {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ s : ℝ)
    {A : Set EntranceSample} (hA : MeasurableSet[phasePastSpace q ρ μ s] A)
    {B : Set (AddCircle fullTurn)} (hD : MeasurableSet B)
    {C : Set (ℝ≥0 → ℝ)} (hC : MeasurableSet C)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    let P := (W.prod W).prod circleAngleLaw
    Tendsto (fun n => P.real (A ∩ ({p | (phasePast q ρ μ (t n) p).2 ∈ B} ∩
        noiseAhead (t n) ⁻¹' C))) atTop
      (𝓝 (P.real A * (circleAngleLaw.real B * (P.map (noiseAhead 0)).real C))) := by
  intro P
  have hu : Tendsto (fun n => (t n - s).toNNReal) atTop atTop :=
    tendsto_real_toNNReal_atTop.comp (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) ht)
  have h := (mix_phase_event hB hW hq hρ μ s hA hD).comp hu
  rw [← mul_assoc]
  refine (h.mul_const _).congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop s)] with n hn
  have hA' := phasePastSpace_mono q ρ μ hn _ hA
  have hb : MeasurableSet[phasePastSpace q ρ μ (t n)]
      {p | (phasePast q ρ μ (t n) p).2 ∈ B} :=
    ⟨_,measurable_snd hD,rfl⟩
  simp only [Function.comp_apply,Real.coe_toNNReal _ (sub_nonneg.mpr hn),
    show s + (t n - s) = t n by ring,← inter_assoc]
  exact (product_noiseAhead hB hW (hA'.inter hb) hC).symm

theorem future_mass {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    (q ρ μ s : ℝ) {B : Set (AddCircle fullTurn)} (hD : MeasurableSet B)
    {C : Set (ℝ≥0 → ℝ)} (hC : MeasurableSet C) :
    let P := (W.prod W).prod circleAngleLaw
    P.real ({p | (phasePast q ρ μ s p).2 ∈ B} ∩ noiseAhead s ⁻¹' C) =
      circleAngleLaw.real B * (P.map (noiseAhead 0)).real C := by
  intro P
  have hb : MeasurableSet[phasePastSpace q ρ μ s]
      {p | (phasePast q ρ μ s p).2 ∈ B} := ⟨_,measurable_snd hD,rfl⟩
  rw [product_noiseAhead hB hW hb hC]
  have he := phase_marginal hB hW q ρ μ s
  have hm := congrArg (fun ν => ν B) he
  rw [Measure.map_apply (measurable_phasePast q ρ μ s).snd hD] at hm
  exact congrArg (· * (P.map (noiseAhead 0)).real C) (congrArg ENNReal.toReal hm)

end IGBlueprint.Lib.N24_4
