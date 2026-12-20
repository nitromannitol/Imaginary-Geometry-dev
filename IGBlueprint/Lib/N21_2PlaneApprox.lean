import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.N21_2Unique

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

def entranceRadius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem entranceRadius_pos (n : ℕ) : 0<entranceRadius n := by unfold entranceRadius;positivity
theorem entranceRadius_tendsto : Tendsto entranceRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def entranceNear (φ : PlaneTest) (n : ℕ) : PlaneTest :=
  φ-planeCutTest φ (entranceRadius n) (entranceRadius_pos n)

def entranceDelta (φ : PlaneTest) (n : ℕ) : PlaneTest :=
  entranceNear φ n-mass (entranceNear φ n) • entrancePlaneAnchor

def entranceApprox (φ : PlaneTest) (n : ℕ) : PlaneTest := φ-entranceDelta φ n

theorem entranceDelta_mass (φ : PlaneTest) (n : ℕ) : mass (entranceDelta φ n)=0 := by
  rw [entranceDelta,mass_sub_smul,mass_entrancePlaneAnchor,mul_one,sub_self]

theorem entranceApprox_away (φ : PlaneTest) (n : ℕ) : (0:ℂ)∉tsupport (entranceApprox φ n) := by
  have h : entranceApprox φ n=planeCutTest φ (entranceRadius n) (entranceRadius_pos n)+mass (entranceNear φ n) • entrancePlaneAnchor := by
    unfold entranceApprox entranceDelta entranceNear
    abel
  rw [h]
  have hA : (0:ℂ)∉tsupport entrancePlaneAnchor := by
    have h := entranceAnchor.tsupport_subset
    have hEq : (entrancePlaneAnchor:ℂ→ℝ)=entranceAnchor := funext (asTest_apply_of_le le_top _)
    rw [hEq]
    exact fun hz=>by
      have hh := h hz
      simp [entranceWindow,points] at hh
      norm_num at hh
  refine notMem_tsupport_iff_eventuallyEq.2 ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (planeCutTest_away φ _ (entranceRadius_pos n)),
    notMem_tsupport_iff_eventuallyEq.1 hA] with z hz₁ hz₂
  change planeCutTest φ (entranceRadius n) (entranceRadius_pos n) z+mass (entranceNear φ n)*entrancePlaneAnchor z=0
  rw [hz₁,hz₂]
  simp

theorem entranceNear_tendsto (φ : PlaneTest) {z : ℂ} (hz : z≠0) :
    Tendsto (fun n=>entranceNear φ n z) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [entranceRadius_tendsto.eventually_lt_const (norm_pos_iff.2 hz)] with n hn
  exact (image_eq_zero_of_notMem_tsupport (f:=entranceNear φ n) (fun h=>
    (not_le_of_gt hn) (mem_closedBall_zero_iff.1 (planeNearTest_support φ _ (entranceRadius_pos n) h)))).symm

theorem entranceNear_abs_le (φ : PlaneTest) (n : ℕ) (z : ℂ) :
    |entranceNear φ n z|≤|φ z| := by
  have hχ := bubbleCutoff_logCutoff_mem_Icc 0 (entranceRadius n/4) (entranceRadius n) z
  change |φ z-logCutoff 0 (entranceRadius n/4) (entranceRadius n) z*φ z|≤|φ z|
  rw [show φ z-logCutoff 0 (entranceRadius n/4) (entranceRadius n) z*φ z=(1-logCutoff 0 (entranceRadius n/4) (entranceRadius n) z)*φ z by ring,abs_mul,abs_of_nonneg (sub_nonneg.2 hχ.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hχ.1])

theorem entranceNear_mass_tendsto (φ : PlaneTest) :
    Tendsto (fun n=>mass (entranceNear φ n)) atTop (𝓝 0) := by
  unfold mass
  rw [← integral_zero (α:=ℂ) (μ:=volume) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun z=>|φ z|)
    (fun n=>(entranceNear φ n).continuous.aestronglyMeasurable)
    (φ.continuous.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.abs)
    (fun n=>ae_of_all _ fun z=>by simpa [Real.norm_eq_abs] using entranceNear_abs_le φ n z) ?_
  filter_upwards [(ae_iff.2 (show (volume:Measure ℂ) {z | ¬z≠0}=0 by simp))] with z hz
  exact entranceNear_tendsto φ hz

theorem entranceDelta_tendsto (φ : PlaneTest) {z : ℂ} (hz : z≠0) :
    Tendsto (fun n=>entranceDelta φ n z) atTop (𝓝 0) := by
  have h := (entranceNear_tendsto φ hz).sub ((entranceNear_mass_tendsto φ).mul_const (entrancePlaneAnchor z))
  change Tendsto (fun n=>entranceNear φ n z-mass (entranceNear φ n)*entrancePlaneAnchor z) atTop (𝓝 0)
  simpa only [zero_mul,sub_zero] using h

end IGBlueprint.Lib.N21_2
