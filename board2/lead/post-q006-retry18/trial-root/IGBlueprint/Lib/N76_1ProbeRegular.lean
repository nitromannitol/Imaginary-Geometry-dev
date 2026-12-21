import IGBlueprint.Lib.N76_1CoupledProbe

/-! The common target-smoothed probes are regular probability measures
with the linear small-ball estimate at the source curve's chord scale. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Metric Topology QuantumZipper GaussianLQG
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1ProbeRegular

open N76_1CircleRead N76_1TargetSmooth N76_1TargetDensity N76_1ProbeMass N76_1BumpScale N76_1CoupledProbe

/-- The probe law may equivalently use the independently scaled bump
coordinate without altering the unit angle. -/
theorem probe_mixture {M : ℂ→ℂ} (hM : Measurable M) {s : ℝ} (hs : 0 < s) :
    base.map (probe M s)=((weight volume (scaledBump s)).prod (circleUnif 0 1)).map
      (fun p : ℂ × ℂ =>M p.2+p.1) := by
  let F : ℂ × ℂ→ℂ := fun p=>M p.2+p.1
  have hF : Measurable F := (hM.comp measurable_snd).add measurable_fst
  let μ := weight volume (scaledBump 1)
  letI : IsProbabilityMeasure μ := bump_probability one_pos
  change (μ.prod (circleUnif 0 1)).map (probe M s)=_
  rw [←bump_scale_law hs,←show (circleUnif 0 1).map id=circleUnif 0 1 from Measure.map_id]
  rw [Measure.map_prod_map μ (circleUnif 0 1) (measurable_const_smul s) measurable_id,
    Measure.map_map hF ((measurable_const_smul s).prodMap measurable_id)]
  rw [Measure.map_id]
  rfl

/-- Linear ball bound in real mass, for the exact probability density. -/
theorem probe_ball {M : ℂ→ℂ} (hM : Measurable M) {s m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hLow : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → m * ‖z-w‖ ≤ ‖M z-M w‖)
    (y : ℂ) {r : ℝ} (hr : 0<r) :
    ((weight volume (targetKernel s ((circleUnif 0 1).map M))) (ball y r)).toReal≤(6/m)*r := by
  let μ := weight volume (scaledBump s)
  letI : IsProbabilityMeasure μ := bump_probability hs
  have hb := mixture_ball_le hM hm hLow μ y hr.le
  rw [←probe_mixture hM hs,probe_law hM hs] at hb
  have he := (measure_mono (μ:=weight volume (targetKernel s ((circleUnif 0 1).map M))) ball_subset_closedBall).trans hb
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity)] at hp
  exact hp.trans (le_of_eq (by ring))

/-- The exact smooth image-circle law is regular because it is a
probability, has bounded support, and has a linear ball-mass bound. -/
theorem probe_regular {M : ℂ→ℂ} (hM : Measurable M) {s m B : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖M z‖ ≤ B)
    (hLow : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → m * ‖z-w‖ ≤ ‖M z-M w‖) :
    IsRegular (weight volume (targetKernel s ((circleUnif 0 1).map M))) := by
  let μ := weight volume (targetKernel s ((circleUnif 0 1).map M))
  letI : IsProbabilityMeasure base := base_probability
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; rw [←probe_law hM hs];infer_instance
  refine ⟨inferInstance,⟨B+s,?_⟩,6/m,1,zero_lt_one,fun y r hr _=>?_⟩
  · rw [←probe_law hM hs,Measure.map_apply (measurable_probe hM s) measurableSet_closedBall.compl]
    apply measure_eq_zero_iff_ae_notMem.2
    letI : IsProbabilityMeasure (weight volume (scaledBump 1)) := bump_probability one_pos
    have h1 := (Measure.quasiMeasurePreserving_fst (μ:=weight volume (scaledBump 1)) (ν:=circleUnif 0 1)).ae unit_bump_ae
    have h2 := (Measure.quasiMeasurePreserving_snd (μ:=weight volume (scaledBump 1)) (ν:=circleUnif 0 1)).ae
      (show ∀ᵐ z∂circleUnif 0 1,‖z‖=1 by simpa using CircleMV.ae_circleUnif 0 1)
    filter_upwards [h1,h2] with p hp hq
    simp only [mem_preimage,mem_compl_iff,not_not]
    change probe M s p∈closedBall (0:ℂ) (B+s)
    rw [mem_closedBall,dist_zero_right,probe]
    calc
      _ ≤ ‖M p.2‖+‖s • p.1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]; linarith [hB _ hq,mul_le_mul_of_nonneg_left hp hs.le]
  · simpa only [Real.rpow_one] using probe_ball hM hs hm hLow y hr

end IGBlueprint.Lib.N76_1ProbeRegular

#print axioms IGBlueprint.Lib.N76_1ProbeRegular.probe_mixture
#print axioms IGBlueprint.Lib.N76_1ProbeRegular.probe_ball
#print axioms IGBlueprint.Lib.N76_1ProbeRegular.probe_regular
