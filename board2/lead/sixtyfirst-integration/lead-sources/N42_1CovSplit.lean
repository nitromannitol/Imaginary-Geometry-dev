import IGBlueprint.Lib.N4_1NoiseCutoff
import InteractingSLE.Spec.Supplement.GW3LawJointIndep

/-! The Green covariance of an open set with disjoint open components
splits for arbitrary ambient tests, including those meeting the explored
set. An active test has zero covariance with every passive residual. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1CovSplit

open QuantumZipper QuantumZipper.K3
open InteractingSLE.Theorem14.GW3Joint

/-- Polarizing the dual Dirichlet norm on disjoint open sets gives the
additive covariance, including for tests that meet their boundary. -/
theorem dualCov_union {C D : Set ℂ} (hC : IsOpen C) (hD : IsOpen D)
    (hCH : C ⊆ H) (hDH : D ⊆ H) (hdis : Disjoint C D)
    {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) :
    dualCov (C∪D) (zeroSpace (C∪D)) μ ν =
      dualCov C (zeroSpace C) μ ν + dualCov D (zeroSpace D) μ ν := by
  have hfin (U : Set ℂ) (hU : IsOpen U) (hUH : U ⊆ H) (m : Measure ℂ) (hm : IsAdmissibleH m) :
      dualNormSq U (zeroSpace U) m ≠ ⊤ :=
    ((dualNormSq_zeroSpace_mono hU hUH).trans_lt (isAdmissibleDual_H_of_isAdmissibleH hm).2.2).ne
  have hs := isAdmissibleH_add hμ hν
  unfold dualCov
  rw [dualNormSq_union_of_disjoint hC hD hdis (μ+ν),
    dualNormSq_union_of_disjoint hC hD hdis μ,dualNormSq_union_of_disjoint hC hD hdis ν,
    ENNReal.toReal_add (hfin C hC hCH _ hs) (hfin D hD hDH _ hs),
    ENNReal.toReal_add (hfin C hC hCH _ hμ) (hfin D hD hDH _ hμ),
    ENNReal.toReal_add (hfin C hC hCH _ hν) (hfin D hD hDH _ hν)]
  ring

/-- The Green covariance against arbitrary ambient tests is additive on
disjoint open sets contained in the half-plane. -/
theorem greenCov_union {C D : Set ℂ} (hC : IsOpen C) (hD : IsOpen D)
    (hCH : C ⊆ H) (hDH : D ⊆ H) (hd : Disjoint C D) (φ ψ : HTest) :
    greenCov (C∪D) φ ψ = greenCov C φ ψ + greenCov D φ ψ := by
  have hp (t : HTest) := isAdmissibleH_testMeasPos_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  have hn (t : HTest) := isAdmissibleH_testMeasNeg_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  unfold greenCov zeroGFFTestCov
  rw [dualCov_union hC hD hCH hDH hd (hp φ) (hp ψ),
    dualCov_union hC hD hCH hDH hd (hp φ) (hn ψ),
    dualCov_union hC hD hCH hDH hd (hn φ) (hp ψ),
    dualCov_union hC hD hCH hDH hd (hn φ) (hn ψ)]
  ring

/-- A measure with no mass in the relevant domain has zero dual
covariance with every other measure of finite mass. -/
theorem dualCov_zero_right {D : Set ℂ} {μ ν : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν D=0) :
    dualCov D (zeroSpace D) μ ν=0 := by
  have h1 : dualNormSq D (zeroSpace D) (μ+ν)=dualNormSq D (zeroSpace D) μ :=
    dualNormSq_congr_integral fun f hf => integral_add_measure_of_null hf hν
  have h2 : dualNormSq D (zeroSpace D) ν=0 := by
    rw [← dualNormSq_zero_measure D]
    exact dualNormSq_congr_integral fun f hf => by
      rw [integral_eq_zero_of_mem_zeroSpace hf hν,integral_zero_measure]
  unfold dualCov
  rw [h1,h2,ENNReal.toReal_zero]
  ring

/-- A test supported outside the open domain has zero covariance in it
with every ambient test. -/
theorem greenCov_off_right {D : Set ℂ} (φ ψ : HTest)
    (hd : Disjoint D (tsupport (ψ : ℂ → ℝ))) : greenCov D φ ψ=0 := by
  have hp (t : HTest) := isAdmissibleH_testMeasPos_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  have hn (t : HTest) := isAdmissibleH_testMeasNeg_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  haveI : IsFiniteMeasure (testMeasPos φ) := (hp φ).1
  haveI : IsFiniteMeasure (testMeasNeg φ) := (hn φ).1
  haveI : IsFiniteMeasure (testMeasPos ψ) := (hp ψ).1
  haveI : IsFiniteMeasure (testMeasNeg ψ) := (hn ψ).1
  have hsub : D ⊆ (tsupport (ψ : ℂ → ℝ))ᶜ := fun z hz hz' => Set.disjoint_left.1 hd hz hz'
  have hP : testMeasPos ψ D=0 := measure_mono_null hsub (LQGMetric.testMeasPos_compl_tsupport ψ)
  have hN : testMeasNeg ψ D=0 := measure_mono_null hsub (LQGMetric.testMeasNeg_compl_tsupport ψ)
  unfold greenCov zeroGFFTestCov
  rw [dualCov_zero_right hP,dualCov_zero_right hN,dualCov_zero_right hP,dualCov_zero_right hN]
  ring

end IGBlueprint.Lib.N42_1CovSplit

#print axioms IGBlueprint.Lib.N42_1CovSplit.greenCov_union
#print axioms IGBlueprint.Lib.N42_1CovSplit.greenCov_off_right
