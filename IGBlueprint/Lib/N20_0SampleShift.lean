import IGBlueprint.Lib.N20_0SampleLaw
import IGBlueprint.Lib.N20_0GapStationary

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS OneStrong

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- Read the two continuous half-lines of a centered bilateral path. -/
def halfPaths (B : ℝ → ℝ) : CPath × CPath :=
  (decC (fun u => B (-(u : ℝ))), decC (fun u => B u))

theorem measurable_halfPaths : Measurable halfPaths :=
  (measurable_decC.comp (Measurable.of_eval fun u => measurable_pi_apply (-(u : ℝ)))).prodMk
    (measurable_decC.comp (Measurable.of_eval fun u => measurable_pi_apply (u : ℝ)))

theorem bilateralNoise_halfPaths {B : ℝ → ℝ} (hB : Continuous B) (hB₀ : B 0 = 0) (t : ℝ) :
    bilateralNoise t (halfPaths B) = B t := by
  have h₁ := decP_of_continuous (hB.comp NNReal.continuous_coe.neg)
  have h₂ := decP_of_continuous (hB.comp NNReal.continuous_coe)
  change decP (fun u : ℝ≥0 => B (-(u : ℝ))) (-t).toNNReal - decP (fun u : ℝ≥0 => B (-(u : ℝ))) 0 +
    (decP (fun u : ℝ≥0 => B u) t.toNNReal - decP (fun u : ℝ≥0 => B u) 0) = B t
  change decP (fun u : ℝ≥0 => B (-(u : ℝ))) = _ at h₁
  change decP (fun u : ℝ≥0 => B (u : ℝ)) = _ at h₂
  rw [h₁, h₂]
  change B (-(↑(-t).toNNReal : ℝ)) - B (-(0 : ℝ)) + (B (↑t.toNNReal : ℝ) - B 0) = B t
  simp only [neg_zero, hB₀, sub_zero]
  by_cases ht : 0 ≤ t
  · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 ht), NNReal.coe_zero, neg_zero, hB₀, zero_add, Real.coe_toNNReal _ ht]
  · have ht' := (not_le.1 ht).le
    rw [Real.toNNReal_of_nonpos ht', NNReal.coe_zero, hB₀, add_zero, Real.coe_toNNReal _ (neg_nonneg.2 ht'), neg_neg]

theorem halfPaths_bilateralNoise (p : CPath × CPath) (hp₁ : p.1.1 0 = 0) (hp₂ : p.2.1 0 = 0) :
    halfPaths (fun t => bilateralNoise t p) = p := by
  have hA : (fun u : ℝ≥0 => bilateralNoise (-(u : ℝ)) p) = p.1.1 := by
    funext u
    have hzero : (- (u : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 u.2)
    simp [bilateralNoise, hzero, RadTransfer.canonBM0, hp₁, hp₂]
  have hB : (fun u : ℝ≥0 => bilateralNoise (u : ℝ) p) = p.2.1 := by
    funext u
    have hzero : (- (u : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 u.2)
    simp [bilateralNoise, hzero, RadTransfer.canonBM0, hp₁, hp₂]
  unfold halfPaths
  rw [hA, hB]
  apply Prod.ext <;> apply Subtype.ext
  · exact decP_of_continuous p.1.2
  · exact decP_of_continuous p.2.2

/-- Changing the Brownian clock origin on its canonical sample space. -/
def shiftNoiseSample (s : ℝ) (p : CPath × CPath) := halfPaths (fun t => shiftedNoise bilateralNoise s t p)

theorem measurable_shiftNoiseSample (s : ℝ) : Measurable (shiftNoiseSample s) :=
  measurable_halfPaths.comp (Measurable.of_eval fun t => (measurable_bilateralNoise _).sub (measurable_bilateralNoise _))

theorem bilateralNoise_shiftNoiseSample (s t : ℝ) (p : CPath × CPath) :
    bilateralNoise t (shiftNoiseSample s p) = shiftedNoise bilateralNoise s t p := by
  apply bilateralNoise_halfPaths
  · exact ((continuous_bilateralNoise p).comp (continuous_const.add continuous_id)).sub continuous_const
  · simp [shiftedNoise]

theorem map_shiftNoiseSample_eq {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW₀ : ∀ᵐ f ∂W, f.1 0 = 0) (s : ℝ) :
    (W.prod W).map (shiftNoiseSample s) = W.prod W := by
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hmap := map_shiftedNoise_eq measurable_bilateralNoise hBr s
  have hB₀ (p : CPath × CPath) : bilateralNoise 0 p = 0 := by simp [bilateralNoise, RadTransfer.canonBM0_zero]
  rw [show (fun p t => shiftedNoise bilateralNoise 0 t p) = fun p t => bilateralNoise t p by
    funext p t; simp [shiftedNoise, hB₀]] at hmap
  have hm : Measurable (fun p : CPath × CPath => fun t => shiftedNoise bilateralNoise s t p) :=
    Measurable.of_eval fun t => (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  change (W.prod W).map (halfPaths ∘ fun p t => shiftedNoise bilateralNoise s t p) = _
  rw [← Measure.map_map measurable_halfPaths hm,
    hmap, Measure.map_map measurable_halfPaths (Measurable.of_eval measurable_bilateralNoise)]
  have hL : (halfPaths ∘ fun p t => bilateralNoise t p) =ᵐ[W.prod W] id := by
    have hf : MeasurePreserving (Prod.fst : CPath × CPath → CPath) (W.prod W) W := measurePreserving_fst
    have hg : MeasurePreserving (Prod.snd : CPath × CPath → CPath) (W.prod W) W := measurePreserving_snd
    filter_upwards [ae_of_ae_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hW₀),
      ae_of_ae_map hg.measurable.aemeasurable (hg.map_eq.symm ▸ hW₀)] with p h₁ h₂
    exact halfPaths_bilateralNoise p h₁ h₂
  rw [Measure.map_congr hL, Measure.map_id]

/-- The angular seed is translated by the phase increment while the Brownian
sample is shifted and recentered. -/
def shiftEntranceSample (q ρ μ s : ℝ) (p : EntranceSample) : EntranceSample :=
  (shiftNoiseSample s p.1, p.2 + (phaseIncrement q ρ μ (fun t => bilateralNoise t p.1) s : AddCircle fullTurn))

theorem measurable_phaseIncrement (q ρ μ s : ℝ) : Measurable (fun b : CPath × CPath =>
    phaseIncrement q ρ μ (fun t => bilateralNoise t b) s) :=
  measurable_const.mul ((measurable_const.mul (measurable_bilateralNoise s)).add measurable_const)

theorem measurable_shiftEntranceSample (q ρ μ s : ℝ) : Measurable (shiftEntranceSample q ρ μ s) :=
  ((measurable_shiftNoiseSample s).comp measurable_fst).prodMk
    (measurable_snd.add ((AddCircle.measurable_mk'.comp (measurable_phaseIncrement q ρ μ s)).comp measurable_fst))

theorem map_shiftEntranceSample_eq {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW₀ : ∀ᵐ f ∂W, f.1 0 = 0) (q ρ μ s : ℝ) :
    ((W.prod W).prod circleAngleLaw).map (shiftEntranceSample q ρ μ s) = (W.prod W).prod circleAngleLaw := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let c (b : CPath × CPath) : AddCircle fullTurn := (phaseIncrement q ρ μ (fun t => bilateralNoise t b) s : ℝ)
  let R (p : EntranceSample) : EntranceSample := (p.1, p.2 + c p.1)
  have hcm : Measurable c := AddCircle.measurable_mk'.comp (measurable_phaseIncrement q ρ μ s)
  have hR : Measurable R := measurable_fst.prodMk (measurable_snd.add (hcm.comp measurable_fst))
  change ((W.prod W).prod circleAngleLaw).map ((Prod.map (shiftNoiseSample s) id) ∘ R) = _
  rw [← Measure.map_map ((measurable_shiftNoiseSample s).prodMap measurable_id) hR,
    map_addCircle_random_shift hcm, ← Measure.map_prod_map _ _ (measurable_shiftNoiseSample s) measurable_id,
    map_shiftNoiseSample_eq hB hW₀ s, Measure.map_id]

end IGBlueprint.Lib.N20_0
