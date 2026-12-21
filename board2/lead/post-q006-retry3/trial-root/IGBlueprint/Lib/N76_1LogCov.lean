import IGBlueprint.Lib.N26_2V
import LQGMetric.Field.ExistGFF
import LQGMetric.Field.MarkovHarm

/-! Variational comparison with the logarithmic covariance of smooth
mean-zero tests, and the exact Dirichlet covariance for compact potentials. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N76_1LogCov

open LQGMetric
open QuantumZipper (zeroSpace dirichletEnergyOn zeroGFFTestCov)

/-- Positivity and Cauchy--Schwarz of logarithmic covariance follow
from the existing Hilbert representation of the whole-plane field. -/
theorem logCov_self_nonneg (p : TestC) (hp : ∫ z,p z=0) : 0≤logCov p p := by
  rw [← GFFExist.inner_testL2_testL2 p p hp hp,real_inner_self_eq_norm_sq]
  positivity

theorem logCov_sq_le (p q : TestC) (hp : ∫ z,p z=0) (hq : ∫ z,q z=0) :
    (logCov p q)^2≤logCov p p*logCov q q := by
  rw [← GFFExist.inner_testL2_testL2 p q hp hq,
    ← GFFExist.inner_testL2_testL2 p p hp hp,
    ← GFFExist.inner_testL2_testL2 q q hq hq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have h := abs_real_inner_le_norm (GFFExist.testL2 p) (GFFExist.testL2 q)
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs,mul_pow] using h'

/-- The bounded-domain variance of a signed test with zero total mass
is bounded above by the full-plane logarithmic energy. -/
theorem variance_le {U : Window} (hadm : ZBAdmissible U) (p : Test U)
    (hp : ∫ z,p z=0) : 0≤zeroGFFTestCov U p p ∧ zeroGFFTestCov U p p≤logCov p p := by
  let P : TestC := ⟨p,p.contDiff,p.hasCompactSupport,subset_univ _⟩
  have hP : ∫ z,P z=0 := hp
  refine ⟨LQGMetric.zeroGFFTestCov_self_nonneg hadm p,N26_2.cov_le_of_forall hadm p (logCov_self_nonneg P hP) ?_⟩
  intro f hf _
  let F := MarkovZB.zsTest hf
  have h := logCov_sq_le P (cmTest F) hP (integral_cmTest F)
  rw [logCov_cmTest_right,logCov_cmTest_cmTest] at h
  change (∫ x,p x*f x)^2≤logCov p p*gradEnergy f at h
  rw [MarkovZB.gradEnergy_eq_dirichletEnergyOn _ hf] at h
  change (∫ x,p x*f x)^2≤logCov p p*dirichletEnergyOn U f at h
  simpa only [mul_comm] using h

/-- Compact potential identity. This applies to the difference of two
concentric radial probability densities once its explicit smooth compact
Newtonian potential has been identified. -/
theorem potential_cov {U : Window} (hadm : ZBAdmissible U)
    (hpos : ∃ g∈zeroSpace (U:Set ℂ),0<dirichletEnergyOn U g)
    (f : MarkovZB.zsSub U) (q : Test U) :
    zeroGFFTestCov U (MarkovHarm.cmTestOn f) q=∫ z,f.1 z*q z := by
  obtain ⟨Ω, mΩ, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  rw [LQGMetric.zeroGFFTestCov_eq_inner hadm,MarkovHarm.zbRiesz_cmTestOn hh hadm,
    real_inner_comm,LQGMetric.inner_zbRiesz_gradFeat hadm hpos q f.2]

end IGBlueprint.Lib.N76_1LogCov

#print axioms IGBlueprint.Lib.N76_1LogCov.logCov_self_nonneg
#print axioms IGBlueprint.Lib.N76_1LogCov.logCov_sq_le
#print axioms IGBlueprint.Lib.N76_1LogCov.variance_le
#print axioms IGBlueprint.Lib.N76_1LogCov.potential_cov
