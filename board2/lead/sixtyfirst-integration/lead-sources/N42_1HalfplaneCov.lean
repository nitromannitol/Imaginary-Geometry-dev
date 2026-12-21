import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N21_1DiskGaussLaw
import IGBlueprint.Lib.N42_1GaussianKernel

/-! The actual half-plane distribution gives continuity of its initial
Green energy through bounded characteristic functions. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex LQGMetric InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1HalfplaneCov

open IGBlueprint.Lib.N2_2Ito

/-- The initial half-plane GFF has its prescribed one-dimensional
characteristic functions on every signed smooth test. -/
theorem halfplane_initial_char (φ : HTest) :
    ∫ h,cexp (I*((h φ:ℝ):ℂ)) ∂(gffLaw hWin fun _ => 0)=charGaussian 0 (greenCov H φ φ) := by
  let ν := gffLaw hWin fun _ => (0:ℝ)
  haveI : IsProbabilityMeasure ν := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (zbAdmissible_of_subset_H (U:=hWin) subset_rfl) locallyIntegrableOn_zero
  have hg : IsZeroBoundaryGFF hWin (fun h : HField => h) ν := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero (zbAdmissible_of_subset_H (U:=hWin) subset_rfl)
  have hG : HasGaussianLaw (fun h : HField => h φ) ν := hg.process.gaussian.hasGaussianLaw_eval φ
  have hvar : Var[fun h : HField => h φ; ν]=greenCov H φ φ := by
    rw [← covariance_self hG.aemeasurable]
    exact hg.process.covariance_eq φ φ
  have hmap := hG.map_eq_gaussianReal
  change ν.map (fun h : HField => h φ)=_ at hmap
  rw [show ∫ h : HField,h φ ∂ν=0 from hg.process.centered φ,hvar] at hmap
  have him : (∫ h : HField,cexp (I*((h φ:ℝ):ℂ)) ∂ν)=
      ∫ x : ℝ,cexp (I*(x:ℂ)) ∂(ν.map (fun h : HField => h φ)) :=
    (integral_map (measurable_distOn_apply φ).aemeasurable
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)).symm
  change (∫ h : HField,cexp (I*((h φ:ℝ):ℂ)) ∂ν)=_
  rw [him,hmap]
  have e (x : ℝ) : cexp (I*(x:ℂ))=cexp (((-(-1:ℝ)*x:ℝ):ℂ)*I) := by congr 1;push_cast;ring
  simp_rw [e,integral_gaussianReal_cexp]
  have hv : 0≤greenCov H φ φ := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg QuantumZipper.isOpen_H subset_rfl φ
  rw [Real.coe_toNNReal _ hv]
  unfold charGaussian
  congr 1
  push_cast
  ring

/-- The initial Green energy is continuous in the test topology, read
from the characteristic function of the actual half-plane distribution. -/
theorem tendsto_halfplane_greenCov {φ : HTest} {ψ : ℕ → HTest} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => greenCov H (ψ k) (ψ k)) atTop (𝓝 (greenCov H φ φ)) := by
  let ν := gffLaw hWin fun _ => (0:ℝ)
  letI : IsProbabilityMeasure ν := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (zbAdmissible_of_subset_H (U:=hWin) subset_rfl) locallyIntegrableOn_zero
  have hc (v : ℝ) : charGaussian 0 v=((Real.exp (-v/2):ℝ):ℂ) := by
    rw [charGaussian,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hlim : Tendsto (fun k => ∫ h : HField,cexp (I*(h (ψ k):ℂ)) ∂ν) atTop
      (𝓝 (∫ h : HField,cexp (I*(h φ:ℂ)) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => ?_) (ae_of_all _ fun h => ?_)
    · exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
        (measurable_distOn_apply (ψ k))))).aestronglyMeasurable
    · rw [IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul]
    · exact ((tendsto_const_nhds (x := I)).mul ((Complex.continuous_ofReal.tendsto _).comp
        ((h.continuous.tendsto φ).comp hψ))).cexp
  simp_rw [show ∀ f : HTest,(∫ h : HField,cexp (I*(h f:ℂ)) ∂ν)=charGaussian 0 (greenCov H f f) from halfplane_initial_char,hc] at hlim
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  simp only [Function.comp_def,Complex.ofReal_re] at hre
  have ht := ((Real.continuousAt_log (Real.exp_ne_zero _)).tendsto).comp hre
  simp only [Function.comp_def,Real.log_exp] at ht
  convert ht.const_mul (-2) using 1 <;> simp <;> ring

/-- The zero-centered form needed in the refined finite-stage kernel. -/
theorem tendsto_halfplane_greenCov_zero {ψ : ℕ → HTest} (hψ : Tendsto ψ atTop (𝓝 0)) :
    Tendsto (fun n => greenCov H (ψ n) (ψ n)) atTop (𝓝 0) := by
  have h := tendsto_halfplane_greenCov hψ
  have h0 : greenCov H (0 : HTest) (0 : HTest) = 0 := by
    change greenCov QuantumZipper.H (0 : HTest) (0 : HTest) = 0
    rw [N2_2Integrand.greenCov_eq_inner QuantumZipper.isOpen_H subset_rfl]
    simp
  simpa only [h0] using h

end IGBlueprint.Lib.N42_1HalfplaneCov

#print axioms IGBlueprint.Lib.N42_1HalfplaneCov.halfplane_initial_char
#print axioms IGBlueprint.Lib.N42_1HalfplaneCov.tendsto_halfplane_greenCov
#print axioms IGBlueprint.Lib.N42_1HalfplaneCov.tendsto_halfplane_greenCov_zero
