import IGBlueprint.Lib.N21_2ClopenCov
import IGBlueprint.Lib.N21_2PointTestCov
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N21_2BanksAll

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 QuantumZipper QuantumZipper.K3 InteractingSLE InteractingSLE.LocalSets LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem exterior_jCoord_bij {e : PlaneRay} (he : e.generated) (s : ℝ) :
    IsConformalBijection (e.jCoord s) (physicalExterior e s) puncDisc := by
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  change IsConformalBijection (e.jCoord s) (points (physicalExterior e s)) puncDisc
  rw [points_physicalExterior he]
  refine ⟨differentiableOn_jCoord hf,?_,?_,?_⟩
  · exact fun _ hz=>jCoord_mem hf hz
  · intro z hz w hw h
    rw [← chart_jCoord hf hz,← chart_jCoord hf hw,h]
  · intro w hw
    exact ⟨chart (e.inv s) w,chart_mem_exterior hf hw,jCoord_chart hf hw⟩

/-- Covariance of physical tests that can cross the residual trace,
as computed in the punctured reciprocal disk. -/
theorem plane_residual_covariance_punctured {e : PlaneRay} (he : e.generated)
    (s : ℝ) (T : ℝ≥0) (hv : (e.inward s).valid)
    (φ ψ : Test (physicalExterior e s)) :
    greenCov (e.outside (s+T)) (asTest ⊤ φ) (asTest ⊤ ψ)=
      greenCov ((e.inward s).residual T\{0})
        (confPushTest (exterior_jCoord_bij he s) φ) (confPushTest (exterior_jCoord_bij he s) ψ) := by
  let V := e.outside (s+T)
  let U := e.exterior s
  have hs := ((he s).2.2.2 s le_rfl).2.1.1
  have ht := isClosed_trace e (s+T) (he (s+T)).1 (he (s+T)).2.2.1
  have hst := isClosed_trace e s (he s).1 (he s).2.2.1
  have hV : IsOpen V := ht.isOpen_compl
  have hU : IsOpen U := by change IsOpen (e.exterior s); rw [← points_physicalExterior he s]; exact (physicalExterior e s).isOpen
  have hVC : IsOpen (V\U) := by
    have hO := isOpen_compl_diff_planePart hst hs.1.1.2.1.1
    have heq : V\U=V∩((e.trace s)ᶜ\U) := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.1,fun h=>hz.1 (trace_mono e (by linarith [T.2]) h),hz.2⟩
      · intro hz
        exact ⟨hz.1,hz.2.2⟩
    rw [heq]
    exact hV.inter hO
  let O : Window := ⟨V∩U,hV.inter hU⟩
  let Q : Window := ⟨(e.inward s).residual T\{0},
    (radial_residual_open hv (show (T:ℝ≥0∞)<(e.inward s).life from ENNReal.coe_lt_top)).1.sdiff isClosed_singleton⟩
  have hOU : (O:Set ℂ)⊆physicalExterior e s := by
    intro z hz
    change z∈points (physicalExterior e s)
    rw [points_physicalExterior he]
    exact hz.2
  have hJ := exterior_jCoord_bij he s
  have hImage : e.jCoord s '' (O:Set ℂ)=(Q:Set ℂ) := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hw := jCoord_mem hs hz.2
      exact ⟨(exterior_outside_iff_residual he s _ hz.2).1 hz.1,hw.2⟩
    · intro hw
      have hw' : w∈puncDisc := ⟨hw.1.1,hw.2⟩
      let z := chart (e.inv s) w
      have hz := chart_mem_exterior hs hw'
      have hzj := jCoord_chart hs hw'
      exact ⟨z,⟨(exterior_outside_iff_residual he s _ hz).2 (hzj.symm ▸ hw.1),hz⟩,hzj⟩
  have hCov := covariance_conformal_subdomain hJ hOU (confBij_restrict hJ hOU hImage) φ ψ
  have hφ : tsupport (asTest ⊤ φ)⊆U := by
    rw [show (⇑(asTest ⊤ φ):ℂ→ℝ)=φ from funext (asTest_apply_of_le le_top φ)]
    change tsupport φ⊆e.exterior s; rw [← points_physicalExterior he s]; exact φ.tsupport_subset
  have hψ : tsupport (asTest ⊤ ψ)⊆U := by
    rw [show (⇑(asTest ⊤ ψ):ℂ→ℝ)=ψ from funext (asTest_apply_of_le le_top ψ)]
    change tsupport ψ⊆e.exterior s; rw [← points_physicalExterior he s]; exact ψ.tsupport_subset
  rw [greenCov_clopen_inter hV hU hVC _ _ hφ hψ]
  rw [show (⇑(asTest ⊤ φ):ℂ→ℝ)=φ from funext (asTest_apply_of_le le_top φ),
    show (⇑(asTest ⊤ ψ):ℂ→ℝ)=ψ from funext (asTest_apply_of_le le_top ψ)]
  exact hCov.symm

/-- The puncture is removable for the covariance of all physical
exterior tests, even when they cross the later trace. -/
theorem plane_residual_covariance {e : PlaneRay} (he : e.generated)
    (s : ℝ) (T : ℝ≥0) (hv : (e.inward s).valid)
    (φ ψ : Test (physicalExterior e s)) :
    greenCov (e.outside (s+T)) (asTest ⊤ φ) (asTest ⊤ ψ)=
      greenCov ((e.inward s).residual T)
        (confPushTest (exterior_jCoord_bij he s) φ) (confPushTest (exterior_jCoord_bij he s) ψ) := by
  rw [plane_residual_covariance_punctured he s T hv]
  apply (greenCov_remove_point (radial_residual_open hv
    (show (T:ℝ≥0∞)<(e.inward s).life from ENNReal.coe_lt_top)).1 0 _ _ ?_ ?_).symm
  all_goals
    intro h
    exact (confPushTest (exterior_jCoord_bij he s) _).tsupport_subset h |>.2 rfl

end IGBlueprint.Lib.N21_2
