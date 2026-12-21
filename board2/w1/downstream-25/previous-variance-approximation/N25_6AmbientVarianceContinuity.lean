import IGBlueprint.Lib.N25_6GroundedKernel
import IGBlueprint.Lib.N25_2GffLaw
import InteractingSLE.GFF.LocalSets.GermMedian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF N25_2

/-- The law of the actual zero-boundary field in a Greenian window
gives continuity of its variance on the ambient test topology.
This works in the centered translated half-plane as well. -/
theorem ambient_variance_tendsto {U : Window} (hU : ZBAdmissible U)
    {ψ : ℕ→Test U} (hψ : Tendsto ψ atTop (𝓝 0)) :
    Tendsto (fun n=>greenCov (points U) (ψ n) (ψ n)) atTop (𝓝 0) := by
  let P:=gffLaw U (fun _=>0)
  letI : IsProbabilityMeasure P:=isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  have hh : IsZeroBoundaryGFF U id P:=isZeroBoundaryGFF_gffLaw_zero hU
  have hchar (χ:Test U) : ∫ f : Fld U,Complex.exp (Complex.I*(f χ:ℂ))∂P=
      ((Real.exp (-(1/2)*greenCov (points U) χ χ):ℝ):ℂ) := by
    have hm : AEMeasurable (fun f:Fld U=>f χ) P:=(measurable_distOn_apply χ).aemeasurable
    have hvar : ∫ f : Fld U,(f χ)^2∂P=greenCov (points U) χ χ := by
      rw [←variance_of_integral_eq_zero hm (hh.process.centered χ),←covariance_self hm,
        hh.process.covariance_eq χ χ]
      rfl
    rw [GFF.integral_exp_I_mul_of_hasGaussianLaw (hh.process.gaussian.hasGaussianLaw_eval χ)
      (hh.process.centered χ),variance_of_integral_eq_zero hm (hh.process.centered χ),hvar]
  have h1 : Tendsto (fun n=>∫ f:Fld U,Complex.exp (Complex.I*(f (ψ n):ℂ))∂P) atTop
      (𝓝 (∫ _ : Fld U,(1:ℂ)∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _=>(1:ℝ)) (fun n=>?_ )
      (integrable_const 1) (fun _=>ae_of_all _ fun _=>(Complex.norm_exp_I_mul_ofReal _).le)
      (ae_of_all _ fun f=>?_ )
    · exact (GFF.measurable_exp_I_mul (measurable_distOn_apply (ψ n))).aestronglyMeasurable
    · have hf : Tendsto (fun n=>f (ψ n)) atTop (𝓝 0) := by
        simpa using (f.continuous.tendsto 0).comp hψ
      have hc := ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).tendsto
        (0:ℝ)).comp hf
      simpa using hc
  simp_rw [hchar] at h1
  rw [integral_const,probReal_univ,one_smul] at h1
  have h2 : Tendsto (fun n=>Real.exp (-(1/2)*greenCov (points U) (ψ n) (ψ n))) atTop (𝓝 1) := by
    have h := (Complex.continuous_re.tendsto _).comp h1
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.one_re] using h
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  simp only [Function.comp_def,Real.log_exp,Real.log_one] at h3
  have h:=h3.const_mul (-2)
  simpa [←mul_assoc] using h

end IGBlueprint.Lib.N25_6
