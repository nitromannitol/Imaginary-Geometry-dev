import IGBlueprint.Lib.N21_2AwayDualNorm
import IGBlueprint.Lib.N21_2WPZeroMass

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 LQGMetric

/-- The logarithmic cutoff is a compactly supported smooth test away
from the entrance point. -/
def planeCutTest (φ : PlaneTest) (R : ℝ) (hR : 0<R) : PlaneTest :=
  ⟨fun z=>logCutoff 0 (R/4) R z*φ z,
    (contDiff_logCutoff 0 (by positivity) (by linarith)).mul φ.contDiff,
    φ.hasCompactSupport.mul_left,by simp [points]⟩

theorem planeCutTest_away (φ : PlaneTest) (R : ℝ) (hR : 0<R) :
    (0:ℂ)∉tsupport (planeCutTest φ R hR) := by
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_)
  filter_upwards [ball_mem_nhds (0:ℂ) (show 0<2*(R/4) by positivity)] with z hz
  have hz' : ‖z-0‖≤2*(R/4) := by rw [← dist_eq_norm];exact hz.le
  change logCutoff 0 (R/4) R z*φ z=0
  rw [bubbleCutoff_logCutoff_eq_zero _ (by positivity) (by linarith) hz',zero_mul]

theorem planeNearTest_support (φ : PlaneTest) (R : ℝ) (hR : 0<R) :
    tsupport (φ-planeCutTest φ R hR : PlaneTest)⊆closedBall 0 R := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  have hnorm : R≤‖z-0‖ := by rw [← dist_eq_norm];exact (not_le.1 hn).le
  have h : (φ-planeCutTest φ R hR : PlaneTest) z=0 := by
    change φ z-logCutoff 0 (R/4) R z*φ z=0
    rw [bubbleCutoff_logCutoff_eq_one _ (by positivity) (by linarith) hnorm,one_mul,sub_self]
  exact hz h

theorem planeNearTest_bound (φ : PlaneTest) (R : ℝ) (hR : 0<R)
    {B : ℝ} (hB : ∀ z,|φ z|≤B) :
    ∀ z,|(φ-planeCutTest φ R hR : PlaneTest) z|≤B := by
  intro z
  have hχ := bubbleCutoff_logCutoff_mem_Icc 0 (R/4) R z
  change |φ z-logCutoff 0 (R/4) R z*φ z|≤B
  rw [show φ z-logCutoff 0 (R/4) R z*φ z=(1-logCutoff 0 (R/4) R z)*φ z by ring,abs_mul,abs_of_nonneg (sub_nonneg.2 hχ.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hχ.1])).trans (hB z)

theorem planeTest_positive_split (φ : PlaneTest) (R : ℝ) (hR : 0<R) :
    testMeasPos φ=testMeasPos (planeCutTest φ R hR)+testMeasPos (φ-planeCutTest φ R hR : PlaneTest) := by
  unfold testMeasPos
  rw [← withDensity_add_left ((planeCutTest φ R hR).continuous.measurable.ennreal_ofReal)]
  congr 1
  funext z
  change ENNReal.ofReal (φ z)=ENNReal.ofReal (logCutoff 0 (R/4) R z*φ z)+
    ENNReal.ofReal (φ z-logCutoff 0 (R/4) R z*φ z)
  have hχ := bubbleCutoff_logCutoff_mem_Icc 0 (R/4) R z
  by_cases hz : 0≤φ z
  · rw [← ENNReal.ofReal_add (mul_nonneg hχ.1 hz) (by nlinarith [mul_le_mul_of_nonneg_right hχ.2 hz])]
    congr 1
    ring
  · have h := le_of_not_ge hz
    rw [ENNReal.ofReal_eq_zero.2 h,ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos hχ.1 h),
      ENNReal.ofReal_eq_zero.2 (by nlinarith [mul_le_mul_of_nonpos_right hχ.2 h]),add_zero]

end IGBlueprint.Lib.N21_2
