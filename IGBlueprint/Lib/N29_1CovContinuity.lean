import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric

/-- Along a continuous family of tests on an admissible domain the variance is
continuous, by dominated convergence of the centered Gaussian characters. -/
theorem continuous_test_variance {U : Window} (hU : ZBAdmissible U)
    {Θ : Type} [TopologicalSpace Θ] [SequentialSpace Θ]
    {φ : Θ → Test U} (hφ : Continuous φ) :
    Continuous fun θ => greenCov (points U) (φ θ) (φ θ) := by
  let P := gffLaw U (fun _ => 0)
  have hP : IsProbabilityMeasure P :=
    N25_2.isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  have hG := N25_2.isZeroBoundaryGFF_gffLaw_zero hU
  let V := fun θ => greenCov (points U) (φ θ) (φ θ)
  let f := fun θ (g : Fld U) => Complex.exp (Complex.I * (g (φ θ) : ℂ))
  have hm (θ : Θ) : Measurable (f θ) :=
    Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
      (measurable_distOn_apply (φ θ)) |>.const_mul Complex.I)
  have hnorm (θ : Θ) (g : Fld U) : ‖f θ g‖ ≤ 1 := by
    rw [show f θ g = Complex.exp ((g (φ θ) : ℂ)*Complex.I) by simp [f,mul_comm],
      Complex.norm_exp_ofReal_mul_I]
  have hchar (θ : Θ) : (∫ g, f θ g ∂P) = (Real.exp (-(1/2)*V θ) : ℂ) := by
    have h := InteractingSLE.GFF.integral_exp_I_mul_of_hasGaussianLaw
      (hG.process.gaussian.hasGaussianLaw_eval (φ θ)) (hG.process.centered (φ θ))
    rwa [← covariance_self (hG.process.measurable (φ θ)).aemeasurable,
      hG.process.covariance_eq] at h
  rw [continuous_iff_seqContinuous]
  intro s θ hs
  have hlim : Tendsto (fun n => ∫ g, f (s n) g ∂P) atTop (𝓝 (∫ g, f θ g ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hm (s n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hnorm (s n)))
    exact Eventually.of_forall fun g => ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp ((map_continuous g).comp hφ)))).tendsto θ).comp hs
  simp only [hchar] at hlim
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  change Tendsto (fun n => Real.exp (-(1/2)*V (s n))) atTop
    (𝓝 (Real.exp (-(1/2)*V θ))) at hre
  have hlog := ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hre).const_mul (-2 : ℝ)
  simp only [Function.comp_apply,Real.log_exp] at hlog
  change Tendsto (fun n => V (s n)) atTop (𝓝 (V θ))
  have heq (x : ℝ) : -2 * (-(1/2)*x) = x := by ring
  simpa only [heq] using hlog

end IGBlueprint.Lib.N29_1
