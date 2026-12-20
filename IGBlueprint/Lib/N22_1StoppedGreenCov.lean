import IGBlueprint.Lib.N22_1CapacityLower
import IGBlueprint.Lib.N22_1StoppedModeClock
import IGBlueprint.Lib.N22_1PlaneTwistStopped
import IGBlueprint.Lib.N22_1TraceAdmissible

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper.CA.Koebe

/-- Polarized covariance of reciprocal tests is the actual mixed
ambient Green covariance on each admissible stopped complement. -/
theorem planeCross_eq_greenCov {e : PlaneRay} {s : ℝ} (he : e.geometricTo s)
    (f g : TestOn puncPlane) :
    planeCross e s f g=greenCov (e.outside s) (planeTest f) (planeTest g) := by
  have hK := isClosed_trace e s he.1 he.2.2.1
  let V : Window := ⟨e.outside s,hK.isOpen_compl⟩
  have hV : ZBAdmissible V := trace_zbAdmissible_to he
  have hne : (points V).Nonempty := by
    let r := Real.exp s/koebeCovConst
    have hr : 0<r := div_pos (Real.exp_pos _) koebeCovConst_pos
    refine ⟨((r+1:ℝ):ℂ),?_⟩
    change ((r+1:ℝ):ℂ)∉e.trace s
    intro hz
    have h := trace_norm_le_capacity ((he.2.2.2 _ le_rfl).2.1.1) hz
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
    change r+1≤r at h
    linarith
  unfold planeCross planeVar
  have hplus : planeTest (f+g)=planeTest f+planeTest g := by simpa using planeTest_lin f g 1 1
  have hminus : planeTest (f-g)=planeTest f-planeTest g := by simpa [sub_eq_add_neg] using planeTest_lin f g 1 (-1)
  rw [hplus,hminus]
  have h₁ := plane_cov_linear_combination hV hne (planeTest f) (planeTest g) 1 1
  simp only [one_smul,one_pow,one_mul,mul_one] at h₁
  rw [show planeTest f-planeTest g=planeTest f+(-1:ℝ) • planeTest g by simp [sub_eq_add_neg]]
  have h₂' := plane_cov_linear_combination hV hne (planeTest f) (planeTest g) 1 (-1)
  simp only [one_smul] at h₂'
  change (greenCov (points V) ((planeTest f+planeTest g : PlaneTest):ℂ→ℝ) ((planeTest f+planeTest g : PlaneTest):ℂ→ℝ) -
    greenCov (points V) ((planeTest f+(-1:ℝ) • planeTest g : PlaneTest):ℂ→ℝ) ((planeTest f+(-1:ℝ) • planeTest g : PlaneTest):ℂ→ℝ))/4=
      greenCov (points V) (planeTest f) (planeTest g)
  rw [h₁,h₂']
  ring

end IGBlueprint.Lib.N22_1
