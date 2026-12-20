import IGBlueprint.Lib.N20_0PhaseFiltration

/-! Future increments together with the phase recover the stationary
sample. Translation of a future observation simply changes its cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

def noiseAhead (t : ℝ) (p : EntranceSample) (u : ℝ≥0) :=
  entranceFuture bilateralNoise t u p.1

theorem measurable_noiseAhead (t : ℝ) : Measurable (noiseAhead t) :=
  Measurable.of_eval fun u => ((measurable_bilateralNoise _).sub
    (measurable_bilateralNoise _)).comp measurable_fst

theorem noiseAhead_shift (q ρ μ t s : ℝ) (p : EntranceSample) :
    noiseAhead t (shiftEntranceSample q ρ μ s p) = noiseAhead (s+t) p := by
  funext u
  simp only [noiseAhead,shiftEntranceSample,entranceFuture,bilateralNoise_shiftNoiseSample,
    shiftedNoise,add_assoc,sub_sub_sub_cancel_right]

theorem angular_shift (q ρ μ t s : ℝ) (p : EntranceSample) :
    (phasePast q ρ μ t (shiftEntranceSample q ρ μ s p)).2 =
      (phasePast q ρ μ (s+t) p).2 := by
  simp only [phasePast,shiftEntranceSample,phaseIncrement,bilateralNoise_shiftNoiseSample,
    shiftedNoise,add_assoc,← AddCircle.coe_add]
  congr 2
  ring

theorem noiseAhead_law {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    (t : ℝ) : ((W.prod W).prod circleAngleLaw).map (noiseAhead t) =
      ((W.prod W).prod circleAngleLaw).map (noiseAhead 0) := by
  have he : noiseAhead t = noiseAhead 0 ∘ shiftEntranceSample 1 0 0 t := by
    funext p
    rw [Function.comp_apply,noiseAhead_shift,add_zero]
  rw [he,← Measure.map_map (measurable_noiseAhead _) (measurable_shiftEntranceSample _ _ _ _),
    map_shiftEntranceSample_eq hB hW]

theorem product_noiseAhead {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    {q ρ μ t : ℝ} {A : Set EntranceSample} (hA : MeasurableSet[phasePastSpace q ρ μ t] A)
    {B : Set (ℝ≥0 → ℝ)} (hD : MeasurableSet B) :
    let P := (W.prod W).prod circleAngleLaw
    P.real (A ∩ noiseAhead t ⁻¹' B) = P.real A * (P.map (noiseAhead 0)).real B := by
  intro P
  have hi := (IndepFun_iff_Indep _ _ _).mp (indep_phasePast_future hB q ρ μ t)
  have he : P (A ∩ noiseAhead t ⁻¹' B) = P A * P (noiseAhead t ⁻¹' B) :=
    (Indep_iff _ _ _).mp hi _ _ hA ⟨_,hD,rfl⟩
  have hl : P.map (noiseAhead t) = P.map (noiseAhead 0) := noiseAhead_law hB hW t
  simp only [Measure.real,he,ENNReal.toReal_mul,← hl,Measure.map_apply (measurable_noiseAhead t) hD]

end IGBlueprint.Lib.N24_4
