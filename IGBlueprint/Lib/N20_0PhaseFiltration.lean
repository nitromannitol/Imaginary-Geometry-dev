import IGBlueprint.Lib.N20_0PhasePast
import IGBlueprint.Lib.RMkStop
import QuantumZipper.Proofs.Probability.StrongMarkov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open QuantumZipper.RS QuantumZipper.StrongMarkov

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- The observable increment history and current angle define the physical
filtration even though an absolute real lift at time zero need not be causal. -/
def phasePastSpace (q ρ μ s : ℝ) : MeasurableSpace EntranceSample := observed (phasePast q ρ μ s)

theorem phasePastSpace_mono (q ρ μ : ℝ) : Monotone (phasePastSpace q ρ μ) := by
  intro s t hst
  let read (p : (ℝ → ℝ) × AddCircle fullTurn) :=
    (fun u => p.1 (min s u) - p.1 s,
      p.2 + (2 / (ρ + 2) * (Real.sqrt q * p.1 s + q * μ * (s - t)) : ℝ))
  have hm : Measurable read := (Measurable.of_eval fun u =>
    ((measurable_pi_apply (min s u)).comp measurable_fst).sub ((measurable_pi_apply s).comp measurable_fst)).prodMk
      (measurable_snd.add (AddCircle.measurable_mk'.comp (measurable_const.mul
        ((measurable_const.mul ((measurable_pi_apply s).comp measurable_fst)).add measurable_const))))
  have he : phasePast q ρ μ s = read ∘ phasePast q ρ μ t := by
    funext p
    apply Prod.ext
    · funext u
      change pastNoiseRead bilateralNoise s p.1 u =
        pastNoiseRead bilateralNoise t p.1 (min s u) - pastNoiseRead bilateralNoise t p.1 s
      simp only [pastNoiseRead, min_eq_right ((min_le_left s u).trans hst), min_eq_right hst]
      ring
    · change p.2 + (phaseIncrement q ρ μ (fun r => bilateralNoise r p.1) s : AddCircle fullTurn) =
        p.2 + (phaseIncrement q ρ μ (fun r => bilateralNoise r p.1) t : AddCircle fullTurn) +
        (2 / (ρ + 2) * (Real.sqrt q * pastNoiseRead bilateralNoise t p.1 s + q * μ * (s - t)) : ℝ)
      rw [add_assoc, ← AddCircle.coe_add]
      congr 2
      simp only [phaseIncrement, pastNoiseRead, min_eq_right hst]
      ring
  rw [phasePastSpace, phasePastSpace, he]
  exact (hm.comp (show Measurable[observed (phasePast q ρ μ t)] (phasePast q ρ μ t) from
    Measurable.of_comap_le le_rfl)).comap_le

theorem phasePastSpace_le (q ρ μ s : ℝ) : phasePastSpace q ρ μ s ≤ (inferInstance : MeasurableSpace EntranceSample) :=
  (measurable_phasePast q ρ μ s).comap_le

/-- A half-line filtration anchored at any deterministic real cut. -/
def phaseFiltration (q ρ μ s : ℝ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace EntranceSample) where
  seq t := phasePastSpace q ρ μ (s + t)
  mono' _ _ h := phasePastSpace_mono q ρ μ (add_le_add_right (NNReal.coe_le_coe.2 h) s)
  le' _ := phasePastSpace_le q ρ μ _

def planeFutureNoise (s : ℝ) (u : ℝ≥0) (p : EntranceSample) : ℝ := -entranceFuture bilateralNoise s u p.1

theorem measurable_planeFutureNoise (s : ℝ) (u : ℝ≥0) : Measurable (planeFutureNoise s u) :=
  (((measurable_bilateralNoise _).sub (measurable_bilateralNoise _)).comp measurable_fst).neg

theorem continuous_planeFutureNoise (s : ℝ) (p : EntranceSample) : Continuous (fun u => planeFutureNoise s u p) :=
  (((continuous_bilateralNoise p.1).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const).neg

theorem planeFutureNoise_zero (s : ℝ) (p : EntranceSample) : planeFutureNoise s 0 p = 0 := by
  simp [planeFutureNoise, entranceFuture]

/-- Every later full future increment path is independent of the completed
physical observation at that cut. This is precisely the hypothesis used by the
strong Markov theorem on the original half-line clock. -/
theorem indep_planeFuture_shift {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (q ρ μ s : ℝ) (t : ℝ≥0) :
    Indep (RMk.hullFilt (phaseFiltration q ρ μ s) ((W.prod W).prod circleAngleLaw) t)
      (observed (smPath (planeFutureNoise s) (fun _ => t))) ((W.prod W).prod circleAngleLaw) := by
  have h := (IndepFun_iff_Indep _ _ _).1 (indep_phasePast_future hB q ρ μ (s + t))
  have hi := RMk.indep_hull h
  have he : smPath (planeFutureNoise s) (fun _ : EntranceSample => t) =
      fun p u => -entranceFuture bilateralNoise (s + t) u p.1 := by
    funext p u
    simp only [smPath, smShift, planeFutureNoise, entranceFuture, NNReal.coe_add, ← add_assoc]
    ring
  have hm : Measurable[observed (fun p : EntranceSample => fun u => entranceFuture bilateralNoise (s + t) u p.1)]
      (smPath (planeFutureNoise s) fun _ => t) := by
    rw [he]
    letI : MeasurableSpace EntranceSample := observed (fun p : EntranceSample => fun u => entranceFuture bilateralNoise (s + t) u p.1)
    have hObs : Measurable (fun p : EntranceSample => fun u => entranceFuture bilateralNoise (s + t) u p.1) :=
      Measurable.of_comap_le le_rfl
    exact Measurable.of_eval fun u => ((measurable_pi_apply u).comp hObs).neg
  exact indep_of_indep_of_le_right hi hm.comap_le

/-- The reciprocal future innovation is a Brownian motion on the sample
probability space. -/
theorem isBrownianReal_planeFutureNoise {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (s : ℝ) :
    IsBrownianReal (planeFutureNoise s) ((W.prod W).prod circleAngleLaw) := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  have h := isBrownianReal_entranceFuture (isBrownianReal_entranceIncrement hB.toIsPreBrownianReal) s
  have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) ((W.prod W).prod circleAngleLaw) (W.prod W) :=
    measurePreserving_fst
  have h' : IsBrownianReal (fun (t : ℝ≥0) (p : EntranceSample) => entranceFuture bilateralNoise s t p.1) ((W.prod W).prod circleAngleLaw) := by
    refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun p =>
      ((continuous_bilateralNoise p.1).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const⟩
    have hm : Measurable (fun p : CPath × CPath => I.restrict (fun t => entranceFuture bilateralNoise s t p)) :=
      Measurable.of_eval fun _ => (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
    refine ⟨(hm.comp measurable_fst).aemeasurable, ?_⟩
    rw [show (fun p : EntranceSample => I.restrict (fun t => entranceFuture bilateralNoise s t p.1)) =
      (fun p : CPath × CPath => I.restrict (fun t => entranceFuture bilateralNoise s t p)) ∘ Prod.fst from rfl,
      ← Measure.map_map hm measurable_fst, hfst.map_eq]
    exact (h.1.hasLaw I).map_eq
  exact h'.neg

end IGBlueprint.Lib.N20_0
