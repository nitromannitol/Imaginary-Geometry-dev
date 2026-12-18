import IGBlueprint.Lib.N21_1DiskGaussLaw
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric

/-- Density of the existing integer-combination tests on the disk. -/
theorem exists_disk_comb_tendsto (φ : DiskTest) :
    ∃ c : ℕ → CoordJ,Tendsto (fun k => comb dWin (c k)) atTop (𝓝 φ) := by
  obtain ⟨n,hn⟩ := exists_exhaustK_superset dWin φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ := mkT dWin φ hn
  have hψφ : iotaK dWin n ψ=φ := by ext; rfl
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.1 (show ψ∈closure (combSub dWin n : Set _) by
    rw [(dense_combSub dWin n).closure_eq];trivial)
  choose c hc using hs
  refine ⟨c,?_⟩
  simp_rw [hc]
  rw [← hψφ]
  exact ((iotaK dWin n).continuous.tendsto ψ).comp hlim

/-- The initial Green energy is continuous in the test topology, read
from the characteristic function of the actual disk distribution. -/
theorem tendsto_disk_greenCov {φ : DiskTest} {ψ : ℕ → DiskTest} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => greenCov D (ψ k) (ψ k)) atTop (𝓝 (greenCov D φ φ)) := by
  let ν := gffLaw dWin fun _ => (0:ℝ)
  letI : IsProbabilityMeasure ν := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible locallyIntegrableOn_zero
  have hc (v : ℝ) : charGaussian 0 v=((Real.exp (-v/2):ℝ):ℂ) := by
    rw [charGaussian,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hlim : Tendsto (fun k => ∫ h : DiskField,cexp (I*(h (ψ k):ℂ)) ∂ν) atTop
      (𝓝 (∫ h : DiskField,cexp (I*(h φ:ℂ)) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => ?_) (ae_of_all _ fun h => ?_)
    · exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
        (measurable_distOn_apply (ψ k))))).aestronglyMeasurable
    · rw [IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul]
    · exact ((tendsto_const_nhds (x := I)).mul ((Complex.continuous_ofReal.tendsto _).comp
        ((h.continuous.tendsto φ).comp hψ))).cexp
  simp_rw [show ∀ f : DiskTest,(∫ h : DiskField,cexp (I*(h f:ℂ)) ∂ν)=charGaussian 0 (greenCov D f f) from disk_initial_char,hc] at hlim
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  simp only [Function.comp_def,Complex.ofReal_re] at hre
  have ht := ((Real.continuousAt_log (Real.exp_ne_zero _)).tendsto).comp hre
  simp only [Function.comp_def,Real.log_exp] at ht
  convert ht.const_mul (-2) using 1 <;> simp <;> ring

end IGBlueprint.Lib.N21_1Pair
