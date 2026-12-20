import IGBlueprint.Lib.N20_0SampleShift
import IGBlueprint.Lib.N20_0TraceUnique
import IGBlueprint.Lib.N20_0GapInvariant

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- The gap depends only on the sample's bilateral increment path. -/
theorem entranceGap_congr_sample {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {B : ℝ → Ω → ℝ} {C : ℝ → Ω' → ℝ} {ω : Ω} {ω' : Ω'}
    (h : ∀ t, B t ω = C t ω') (q ρ μ : ℝ) : entranceGap q ρ μ B ω = entranceGap q ρ μ C ω' := by
  funext t
  unfold entranceGap
  congr 1
  funext n
  unfold entranceGapApprox
  rw [RMk.radProc_congr' (B₂ := entranceIncrement C n) (ω₂ := ω') (fun u => by simp only [entranceIncrement, h])]

/-- Normalization of a continuous angle path preserves all its phases. -/
theorem cis_normalizedPhaseDriver (q ρ μ θ : ℝ) (B X : ℝ → ℝ) (t : ℝ) :
    cis (normalizedPhaseDriver q ρ μ θ B X t) = cis (phaseDriver q ρ μ θ B X t) := by
  unfold normalizedPhaseDriver
  rw [sub_eq_add_neg, ← cis_mul_cis, ← cis_mul_cis, cis_fracTurn_view, cis_mul_cis, cis_mul_cis]
  rw [add_neg_cancel_right]

/-- Recentered noise, the shifted gap and the rotated seed give exactly the
viewed-at angular coordinates, including the normalization of the real lift. -/
theorem angles_rawEntranceRay_shift {q ρ μ s : ℝ} (p : EntranceSample)
    (hX : entranceGap q ρ μ bilateralNoise (shiftNoiseSample s p.1) =
      fun t => entranceGap q ρ μ bilateralNoise p.1 (s+t)) :
    (rawEntranceRay q ρ μ (shiftEntranceSample q ρ μ s p)).U = ((rawEntranceRay q ρ μ p).viewedAt s).U ∧
      (rawEntranceRay q ρ μ (shiftEntranceSample q ρ μ s p)).X = ((rawEntranceRay q ρ μ p).viewedAt s).X := by
  let X := entranceGap q ρ μ bilateralNoise p.1
  let θ := phaseAngle p.2
  let θ' := phaseAngle (p.2 + (phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) s : AddCircle fullTurn))
  let A := phaseDriver q ρ μ θ (fun t => bilateralNoise t p.1) X
  let A' := phaseDriver q ρ μ θ' (fun t => bilateralNoise t (shiftNoiseSample s p.1))
    (entranceGap q ρ μ bilateralNoise (shiftNoiseSample s p.1))
  have hθ : cis θ' = cis (θ + phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) s) := by
    rw [← circlePhase_coe, ← circlePhase_coe, AddCircle.coe_add]
    dsimp [θ, θ']
    rw [phaseAngle_coe, phaseAngle_coe]
  have hA (t : ℝ) : A' t = A (s+t) + θ' - (θ + phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) s) := by
    dsimp [A,A']
    rw [hX]
    unfold phaseDriver phaseIncrement
    dsimp only
    rw [bilateralNoise_shiftNoiseSample]
    unfold shiftedNoise
    dsimp [X]
    ring
  have hc (t : ℝ) : cis (A' t) = cis (A (s+t)) := by
    rw [hA t, sub_eq_add_neg, ← cis_mul_cis, ← cis_mul_cis, hθ, cis_mul_cis, cis_mul_cis, add_neg_cancel_right]
  refine ⟨?_, ?_⟩
  · funext t
    change A' t + fracTurn (A' 0) - A' 0 =
      fracTurn (A s + fracTurn (A 0) - A 0) + ((A (t+s) + fracTurn (A 0) - A 0) - (A s + fracTurn (A 0) - A 0))
    have hA0 : fracTurn (A' 0) = fracTurn (A s) := by simpa only [fracTurn, add_zero] using congrArg Complex.arg (hc 0)
    have hAs : fracTurn (A s + fracTurn (A 0) - A 0) = fracTurn (A s) :=
      congrArg Complex.arg (cis_normalizedPhaseDriver q ρ μ θ (fun t => bilateralNoise t p.1) X s)
    rw [hA t, hA0, hAs, hA 0, add_zero, add_comm t s]
    ring
  · funext t
    exact (congrFun hX t).trans (by rw [show s+t=t+s by ring]; rfl)

/-- On the canonical product Wiener and angular sample law, shifting the
sample is exactly the capacity-view shift of the generated ray. -/
theorem ae_rawEntranceRay_shift {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW₀ : ∀ᵐ f ∂W, f.1 0 = 0)
    (s : ℝ) : (fun p => (rawEntranceRay q ρ μ p).viewedAt s) =ᵐ[((W.prod W).prod circleAngleLaw)]
      rawEntranceRay q ρ μ ∘ shiftEntranceSample q ρ μ s := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hShift := ae_entranceGap_shift (q := q) (μ := μ) hq hρ measurable_bilateralNoise continuous_bilateralNoise hBr s
  have hR := rawEntranceRay_ae_generated (q := q) (μ := μ) hq hρ hB
  have hmap := map_shiftEntranceSample_eq hB hW₀ q ρ μ s
  have hShiftGood := ae_of_ae_map (measurable_shiftEntranceSample q ρ μ s).aemeasurable (hmap.symm ▸ hR)
  have hf : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) ((W.prod W).prod circleAngleLaw) (W.prod W) := measurePreserving_fst
  filter_upwards [hR, hShiftGood, ae_of_ae_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hShift)] with p hRp hSp hs
  have hX := (entranceGap_congr_sample (ω := shiftNoiseSample s p.1) (ω' := p.1)
    (B := bilateralNoise) (C := shiftedNoise bilateralNoise s) (fun t => bilateralNoise_shiftNoiseSample s t p.1) q ρ μ).trans hs
  obtain ⟨hU, hX'⟩ := angles_rawEntranceRay_shift p hX
  exact generated_unique_of_shared_angles (generated_viewedAt hRp.1 s) hSp.1 hU.symm hX'.symm

/-- The measurable image law of the continuous sample version is invariant
under every real capacity shift. -/
theorem entranceRay_viewedAt_law {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW₀ : ∀ᵐ f ∂W, f.1 0 = 0)
    {R : EntranceSample → PlaneRay} (hR : Measurable R)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hP : ∀ᵐ a ∂(((W.prod W).prod circleAngleLaw).map R), a.generated ∧ Continuous a.X) (s : ℝ) :
    ((((W.prod W).prod circleAngleLaw).map R).map (fun a => a.viewedAt s)) = ((W.prod W).prod circleAngleLaw).map R := by
  have hmap := map_shiftEntranceSample_eq hB hW₀ q ρ μ s
  rw [AEMeasurable.map_map_of_aemeasurable (aemeasurable_viewedAt hP s) hR.aemeasurable]
  have hS := ae_rawEntranceRay_shift (μ := μ) hq hρ hB hW₀ s
  have hE := ae_of_ae_map (measurable_shiftEntranceSample q ρ μ s).aemeasurable (hmap.symm ▸ he)
  calc
    _ = ((W.prod W).prod circleAngleLaw).map (R ∘ shiftEntranceSample q ρ μ s) := by
      apply Measure.map_congr
      filter_upwards [he, hS, hE] with p hp hs hE'
      change (R p).viewedAt s = R (shiftEntranceSample q ρ μ s p)
      rw [hp, hE']
      exact hs
    _ = _ := by rw [← Measure.map_map hR (measurable_shiftEntranceSample q ρ μ s), hmap]

end IGBlueprint.Lib.N20_0
