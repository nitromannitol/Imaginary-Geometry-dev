import IGBlueprint.Lib.N20_0PhaseFiltration
import IGBlueprint.Lib.N20_0CausalTrace
import IGBlueprint.Lib.N20_0StationaryLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS

/-- The physical past sigma field completed within the original measurable
sample space. -/
def planePastHull (P : Measure EntranceSample) (q ρ μ t : ℝ) : MeasurableSpace EntranceSample :=
  (inferInstance : MeasurableSpace EntranceSample) ⊓ OneLaw.aeHull (phasePastSpace q ρ μ t) P

theorem planePastHull_mono (P : Measure EntranceSample) (q ρ μ : ℝ) : Monotone (planePastHull P q ρ μ) := by
  intro s t hst
  exact inf_le_inf_left _ (RMk.aeHull_mono (phasePastSpace_mono q ρ μ hst) P)

theorem phasePastSpace_le_hull (P : Measure EntranceSample) (q ρ μ t : ℝ) :
    phasePastSpace q ρ μ t ≤ planePastHull P q ρ μ t :=
  le_inf (phasePastSpace_le q ρ μ t) fun A hA => ⟨A, hA, Filter.EventuallyEq.rfl⟩

/-- The completed observational sigma field is stable under measurable almost
sure modifications of an already measurable observation. -/
theorem measurable_planePastHull_congr {P : Measure EntranceSample} {q ρ μ t : ℝ}
    {A : Type} [MeasurableSpace A] {f g : EntranceSample → A} (hf : Measurable f)
    (hg : Measurable[planePastHull P q ρ μ t] g) (he : f =ᵐ[P] g) :
    Measurable[planePastHull P q ρ μ t] f := by
  intro S hS
  obtain ⟨Z, hZ, hZe⟩ := (MeasurableSpace.measurableSet_inf.1 (hg hS)).2
  refine MeasurableSpace.measurableSet_inf.2 ⟨hf hS, ⟨Z, hZ, ?_⟩⟩
  filter_upwards [he, hZe] with p hp hp'
  simpa only [mem_preimage, hp] using hp'

/-- Every earlier gap value of the measurable entrance ray is known in the
completed physical observation at the present cut. -/
theorem measurable_gap_at_past {q ρ μ : ℝ} (hρ : -2 < ρ) {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) {R : EntranceSample → PlaneRay} (hR : Measurable R)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ) {s t : ℝ} (hst : s ≤ t) :
    Measurable[planePastHull ((W.prod W).prod circleAngleLaw) q ρ μ t] (fun p => (R p).X s) := by
  let P := (W.prod W).prod circleAngleLaw
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hobs : Measurable[phasePastSpace q ρ μ s] (fun p : EntranceSample => pastNoiseRead bilateralNoise s p.1) := by
    letI : MeasurableSpace EntranceSample := phasePastSpace q ρ μ s
    exact measurable_fst.comp (Measurable.of_comap_le (f := phasePast q ρ μ s) le_rfl)
  have hm : Measurable[phasePastSpace q ρ μ s] (fun p : EntranceSample => pastGapRead q ρ μ bilateralNoise s p.1) := by
    have hRead := measurable_pastGapRead (q := q) (μ := μ) hρ continuous_bilateralNoise s
    rw [entrancePastSpace_eq_read] at hRead
    have hf : @Measurable EntranceSample (CPath × CPath) (phasePastSpace q ρ μ s)
        (observed (pastNoiseRead bilateralNoise s)) Prod.fst := measurable_comap_iff.2 hobs
    exact hRead.comp hf
  have hfull : Measurable[planePastHull P q ρ μ s] (fun p : EntranceSample => pastGapRead q ρ μ bilateralNoise s p.1) :=
    hm.mono (phasePastSpace_le_hull P q ρ μ s) le_rfl
  have hcausal := ae_pastGapRead_eq (q := q) (μ := μ) hρ measurable_bilateralNoise continuous_bilateralNoise hBr s
  have heq : (fun p => (R p).X s) =ᵐ[P] fun p => pastGapRead q ρ μ bilateralNoise s p.1 := by
    have hf : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) P (W.prod W) := measurePreserving_fst
    filter_upwards [he, ae_of_ae_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hcausal)] with p hp hC
    rw [hp]
    exact hC.symm
  have h := measurable_planePastHull_congr ((measurable_pi_apply s).comp (measurable_planeX.comp hR)) hfull heq
  exact h.mono (planePastHull_mono P q ρ μ hst) le_rfl

/-- A continuous real driver reconstructed causally from the current phase
and the entire clipped past. -/
def clippedPastDriver (q ρ μ t : ℝ) (R : EntranceSample → PlaneRay) (p : EntranceSample) (s : ℝ) : ℝ :=
  phaseAngle (phasePast q ρ μ t p).2 +
    2 / (ρ + 2) * (Real.sqrt q * pastNoiseRead bilateralNoise t p.1 s + q * μ * (min t s - t)) -
      ρ / (ρ + 2) * (R p).X (min t s)

theorem clippedPastDriver_continuous (q ρ μ t : ℝ) {R : EntranceSample → PlaneRay} {p : EntranceSample}
    (hX : Continuous (R p).X) : Continuous (clippedPastDriver q ρ μ t R p) := by
  have hB := continuous_bilateralNoise p.1
  unfold clippedPastDriver pastNoiseRead
  fun_prop

theorem clippedPastDriver_cis {q ρ μ t : ℝ} {R : EntranceSample → PlaneRay} {p : EntranceSample}
    (he : R p = rawEntranceRay q ρ μ p) {s : ℝ} (hs : s ≤ t) :
    cis (clippedPastDriver q ρ μ t R p s) = cis ((R p).U s) := by
  rw [he]
  let X := entranceGap q ρ μ bilateralNoise p.1
  let A := phaseDriver q ρ μ (phaseAngle p.2) (fun r => bilateralNoise r p.1) X
  have hphase : cis (phaseAngle (phasePast q ρ μ t p).2) =
      cis (phaseAngle p.2 + phaseIncrement q ρ μ (fun r => bilateralNoise r p.1) t) := by
    rw [← circlePhase_coe, ← circlePhase_coe, AddCircle.coe_add, phaseAngle_coe, phaseAngle_coe]
    rfl
  rw [show (rawEntranceRay q ρ μ p).U s = normalizedPhaseDriver q ρ μ (phaseAngle p.2) (fun r => bilateralNoise r p.1) X s from rfl, cis_normalizedPhaseDriver]
  unfold clippedPastDriver
  rw [he]
  rw [min_eq_right hs, show pastNoiseRead bilateralNoise t p.1 s = bilateralNoise s p.1 - bilateralNoise t p.1 by simp [pastNoiseRead, hs],
    sub_eq_add_neg, ← cis_mul_cis, ← cis_mul_cis, hphase, cis_mul_cis, cis_mul_cis]
  change cis _ = cis (A s)
  congr 1
  dsimp [A, X, rawEntranceRay, phaseDriver, phaseIncrement]
  ring

/-- The full frozen physical past of the measurable entrance ray is adapted
to the completed causal noise-and-phase observation, including its trace. -/
theorem measurable_planePast_at_cut {q ρ μ : ℝ} (hρ : -2 < ρ) {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) {R : EntranceSample → PlaneRay} (hR : Measurable R)
    (hRc : ∀ p, Continuous (R p).X)
    (he : R =ᵐ[((W.prod W).prod circleAngleLaw)] rawEntranceRay q ρ μ)
    (hg : ∀ᵐ p ∂((W.prod W).prod circleAngleLaw), (R p).generated) (t : ℝ) :
    Measurable[planePastHull ((W.prod W).prod circleAngleLaw) q ρ μ t] (fun p => (R p).past t) := by
  let P := (W.prod W).prod circleAngleLaw
  let H := planePastHull P q ρ μ t
  let V := clippedPastDriver q ρ μ t R
  have hObs : Measurable[H] (phasePast q ρ μ t) :=
    Measurable.of_comap_le (phasePastSpace_le_hull P q ρ μ t)
  have hV : Measurable[H] V := by
    letI : MeasurableSpace EntranceSample := H
    apply Measurable.of_eval
    intro s
    exact ((measurable_phaseAngle.comp (measurable_snd.comp hObs)).add
      (measurable_const.mul ((measurable_const.mul ((measurable_pi_apply s).comp (measurable_fst.comp hObs))).add
        measurable_const))).sub (measurable_const.mul (measurable_gap_at_past hρ hB hR he (min_le_left _ _)))
  have hcis : Continuous cis := by unfold cis; fun_prop
  apply Measurable.of_eval
  intro s
  let u := min t s
  have hXm := measurable_gap_at_past hρ hB hR he (min_le_left t s)
  have hcM : Measurable[H] (fun p => cis ((R p).U u)) := by
    apply measurable_planePastHull_congr (hcis.measurable.comp ((measurable_pi_apply u).comp (measurable_planeU.comp hR)))
      (hcis.measurable.comp ((measurable_pi_apply u).comp hV))
    filter_upwards [he] with p hp
    exact (clippedPastDriver_cis hp (min_le_left t s)).symm
  have hηM : Measurable[H] (fun p => (R p).η u) := by
    apply measurable_planePastHull_congr ((measurable_pi_apply u).comp (measurable_planeη.comp hR))
      ((measurable_exteriorTipM u).comp hV)
    filter_upwards [he,hg] with p hp hgen
    exact (exteriorTipM_of_prefix hgen (clippedPastDriver_continuous q ρ μ t (hRc p))
      (fun r hr => clippedPastDriver_cis hp (hr.trans (min_le_left t s)))).symm
  simp only [PlaneRay.past, min_comm s t]
  change Measurable[H] (fun p => (cis ((R p).U u), (R p).X u, (R p).η u))
  exact hcM.prodMk (hXm.prodMk hηM)

end IGBlueprint.Lib.N20_0
