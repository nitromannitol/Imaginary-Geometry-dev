import IGBlueprint.Lib.N20_0RecordStop
import IGBlueprint.Lib.N20_0PhaseMarginal

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS QuantumZipper.StrongMarkov RMk RadTransfer

/-- The actual canonical entrance ray restarts with the reciprocal radial
kernel at any record stop bounded below by a deterministic real cut. -/
theorem entranceRestart_boundedBelow {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W)
    {R : EntranceSample → PlaneRay} (hR : Measurable R) (hc : ∀ p, R p ∈ planeCont)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hg : ∀ᵐ p ∂((W.prod W).prod circleAngleLaw), (R p).generated)
    {τ : PlaneRay → ℝ} (hτ : Measurable τ)
    (hstop : RecordStop (((W.prod W).prod circleAngleLaw).map R) PlaneRay.past τ)
    (s : ℝ) (hbound : ∀ a, s ≤ τ a) :
    PlaneRestart q ρ μ (((W.prod W).prod circleAngleLaw).map R) τ := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let Q := (W.prod W).prod circleAngleLaw
  let F := hullFilt (phaseFiltration q ρ μ s) Q
  let T (p : EntranceSample) := (τ (R p) - s).toNNReal
  have hT : IsStoppingTime F (fun p => (T p : WithTop ℝ≥0)) :=
    isStoppingTime_entranceRecord hρ hB hR hc he hg hτ hstop s hbound
  have ht (p : EntranceSample) : s + (T p : ℝ) = τ (R p) := by
    change s + (↑((τ (R p) - s).toNNReal) : ℝ) = τ (R p)
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (hbound _))]
    ring
  let B := planeFutureNoise s
  let B' := smShift B T
  have hTm : Measurable T := continuous_real_toNNReal.measurable.comp ((hτ.comp hR).sub_const s)
  have hBm := measurable_planeFutureNoise s
  have hBc := continuous_planeFutureNoise s
  have hBr := isBrownianReal_planeFutureNoise hB s
  have hind := indep_planeFuture_shift hB q ρ μ s
  have hB'm (u : ℝ≥0) : Measurable (B' u) := by
    have hm : Measurable (Function.uncurry B) := measurable_uncurry_of_continuous_of_measurable hBc hBm
    exact (hm.comp ((hTm.add_const u).prodMk measurable_id)).sub (hm.comp (hTm.prodMk measurable_id))
  have hB'c : ∀ p, Continuous (B' · p) := continuous_smShift hBc T
  have hB'₀ (p : EntranceSample) : B' 0 p = 0 := by simp [B', smShift]
  have hB'r := isBrownianReal_smShift hBr.toIsPreBrownianReal hBc hBm hind hT
  let H := toCPath B' hB'c
  have hH : Measurable H := measurable_toCPath hB'm hB'c
  have hH₀ : ∀ᵐ b ∂Q.map H, b.1 0 = 0 :=
    (ae_map_iff hH.aemeasurable (measurableSet_eq_fun (measurable_canonBM 0) measurable_const)).2 (ae_of_all _ hB'₀)
  have hBH := isBrownianReal_canonBM hB'r.toIsPreBrownianReal hB'm hB'c
  have hBH₀ : IsBrownianReal canonBM0 (Q.map H) := by
    refine ⟨hBH.toIsPreBrownianReal.congr fun u => ?_, ae_of_all _ continuous_canonBM0⟩
    filter_upwards [hH₀] with p hp
    simp [canonBM, canonBM0, hp]
  have hξT : Measurable[hT.measurableSpace] (fun p => (R p).record ρ (τ (R p))) := by
    simpa only [ht] using measurable_entranceRecord_stopped hρ hB hR hc he hg hT
  have hI : IndepFun (fun p => (R p).record ρ (τ (R p))) H Q := by
    have hi := indepFun_smPath hBr.toIsPreBrownianReal hBc hBm hind hT hξT
    rw [IndepFun_iff_Indep] at hi ⊢
    have hm : Measurable[observed (smPath B T)] H :=
      @measurable_toCPath EntranceSample (observed (smPath B T)) B'
        (fun t => (measurable_pi_apply t).comp (show Measurable[observed (smPath B T)] (smPath B T) from
          Measurable.of_comap_le le_rfl)) hB'c
    exact indep_of_indep_of_le_right hi hm.comap_le
  have hGap := ae_entranceGap_allCuts (μ := μ) hq hρ measurable_bilateralNoise continuous_bilateralNoise
    (isBrownianReal_entranceIncrement hB.toIsPreBrownianReal)
  have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) Q (W.prod W) := measurePreserving_fst
  have hs : ∀ᵐ p ∂Q, ((R p).inward (τ (R p))).solves q (-μ) ((R p).initial ρ (τ (R p)))
      (fun u => canonBM0 u (H p)) := by
    filter_upwards [he, ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hGap)] with p hp hG
    have hcanon (u : ℝ≥0) : canonBM0 u (H p) = -(bilateralNoise (τ (R p) + (u : ℝ)) p.1 - bilateralNoise (τ (R p)) p.1) := by
      change B' u p - B' 0 p = _
      rw [hB'₀, sub_zero]
      simp only [B', B, smShift, planeFutureNoise, entranceFuture, NNReal.coe_add, ← add_assoc, ht]
      ring
    have hsol := inward_solves_phaseDriver (θ := phaseAngle p.2) hρ (continuous_bilateralNoise p.1) (hG (τ (R p)))
      (η := (rawEntranceRay q ρ μ p).η)
    rw [show (fun u => canonBM0 u (H p)) = _ from funext hcanon]
    rw [hp] at hsol ⊢
    exact hsol
  exact planeRestart_of_independent_noise hq hρ hR hc hg hτ hH hBH₀ hI hs

end IGBlueprint.Lib.N20_0
