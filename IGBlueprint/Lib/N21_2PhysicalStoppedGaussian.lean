import IGBlueprint.Lib.N21_2ResidualCov
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N21_2StopLiftRead
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem chartTerm_continuousOn (p : Seed) {e : PlaneRay} (he : e.generated) (s : ℝ) :
    ContinuousOn (e.chartTerm p s) (e.exterior s) := (chartTerm_harmonic p he s).continuousOn

/-- The full exterior pullback of each test uses the conformal push
into the punctured reciprocal disk, embedded into the entire disk. -/
theorem exterior_pull_test (p : Seed) {e : PlaneRay} (he : e.generated) (s : ℝ)
    (φ : Test (physicalExterior e s)) (g : DiskField) :
    pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) g φ=
      g (asTest dWin (confPushTest (exterior_jCoord_bij he s) φ))+
      ∫ z,e.chartTerm p s z*φ z := by
  let V := physicalExterior e s
  let f := e.jCoord s
  have hb : ContinuousOn (e.chartTerm p s) (points V) := by rw [points_physicalExterior he];exact chartTerm_continuousOn p he s
  have hJ := exterior_jCoord_bij he s
  have hsub : puncDisc≤dWin := by change (puncDisc:Set ℂ)⊆points dWin;rw [points_diskWin];exact fun _ hz=>hz.1
  have hm : MapsTo f (points V) (points dWin) := fun z hz=>hsub (hJ.2.mapsTo hz)
  obtain ⟨P,hPs,hRule,hInt,hJac⟩ := N4_6FieldCompose.pullAdd_rule (U:=dWin) hJ.1 hJ.2.injOn hm hb
  rw [hRule]
  congr 1
  apply congrArg (fun ψ : DiskTest=>g ψ)
  apply TestFunction.ext
  intro w
  by_cases hw : w∈puncDisc
  · obtain ⟨z,hz,rfl⟩ := hJ.2.surjOn hw
    rw [asTest_apply_of_le hsub]
    have hne : deriv f z≠0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hJ.1 hJ.2.injOn hz
    have hinv (z : ℂ) (hz : z∈points V) : Function.invFunOn f (points V) (f z)=z := hJ.2.injOn.leftInvOn_invFunOn hz
    have hder := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hJ.1 hJ.2.injOn hinv ⟨z,hz,rfl⟩
    rw [hinv z hz] at hder
    have hder' : deriv (Function.invFunOn f (points V)) (f z)=(deriv f z)⁻¹ := hder.deriv
    have hp : confPushTest hJ φ (f z)*‖deriv f z‖^2=φ z := by
      change (puncDisc:Set ℂ).indicator (fun y=>‖deriv (Function.invFunOn f (points V)) y‖^2 * φ (Function.invFunOn f (points V) y)) (f z)*_=_
      rw [indicator_of_mem (hJ.2.mapsTo hz),hder',hinv z hz,norm_inv]
      field_simp [norm_ne_zero_iff.2 hne]
    exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hne)) ((hJac φ z hz).trans hp.symm)
  · have hP : P φ w=0 := image_eq_zero_of_notMem_tsupport (fun h=>hw (by obtain ⟨z,hz,rfl⟩ := hPs φ h;exact hJ.2.mapsTo hz))
    have hQ : confPushTest hJ φ w=0 := image_eq_zero_of_notMem_tsupport (fun h=>hw ((confPushTest hJ φ).tsupport_subset h))
    rw [hP,asTest_apply_of_le hsub,hQ]

theorem physical_stopped_gaussian (p : Seed) {e : PlaneRay} (he : e.generated) (s : ℝ)
    (t : ℝ≥0) (hv : (e.inward s).valid) (ν : Measure DiskField) [IsProbabilityMeasure ν]
    (M : DiskField) (hG : ∀ ψ : DiskTest,ν.map (fun g=>g ψ)=
      gaussianReal (M ψ) (greenCov ((e.inward s).residual t) ψ ψ).toNNReal)
    (φ : Test (physicalExterior e s)) (c : ℝ) :
    ν.map (fun g=>shift (pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) g) c φ)=
      gaussianReal (shift (pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) M) c φ)
        (greenCov (e.outside (s+t)) (asTest ⊤ φ) (asTest ⊤ φ)).toNNReal := by
  let ψ : DiskTest := asTest dWin (confPushTest (exterior_jCoord_bij he s) φ)
  let C := ∫ z,e.chartTerm p s z*φ z
  let d := C+c*mass φ
  have heval (g : DiskField) : shift (pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) g) c φ=g ψ+d := by
    rw [shift_apply_window,exterior_pull_test p he s φ]
    ring
  have hF : Measurable (fun g : DiskField=>shift (pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) g) c φ) := by
    simp_rw [heval]
    exact (measurable_distOn_apply ψ).add_const _
  have hcov : greenCov (e.outside (s+t)) (asTest ⊤ φ) (asTest ⊤ φ)=greenCov ((e.inward s).residual t) ψ ψ := by
    rw [plane_residual_covariance he s t hv]
    have hsub : puncDisc≤dWin := by change (puncDisc:Set ℂ)⊆points dWin;rw [points_diskWin];exact fun _ hz=>hz.1
    simp only [ψ]
    congr 1 <;> exact funext (fun z=>(asTest_apply_of_le hsub _ z).symm)
  have hpos := disk_greenCov_self_nonneg (radial_residual_open hv (show (t:ℝ≥0∞)<(e.inward s).life from ENNReal.coe_lt_top)).1 sdiff_subset ψ
  rw [hcov,heval]
  apply gaussian_of_rational_chars hF _ _ hpos
  intro q
  simp_rw [heval,show ∀ x : ℝ,(q:ℝ)*(x+d)=(q:ℝ)*d+(q:ℝ)*x by intro x;ring,cis_add,integral_const_mul]
  rw [gaussian_eval_char hpos (hG ψ),charGaussian,charGaussian]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N21_2
