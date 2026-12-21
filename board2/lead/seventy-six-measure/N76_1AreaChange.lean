import IGBlueprint.Lib.N76_1ChartDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-! Exact area change of variables for the guarded frozen source
approximant, on any compactly supported test in the chart image. The
additive Jacobian correction cancels through the actual density. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory QuantumZipper
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1AreaChange
open N76_1ChartDensity N76_1FreeWindowCore N76_1WindowRestrict

/-- The regularized area integral is supported in the source window. -/
theorem area_supported {V : Window} (γ : ℝ) (h : Fld V) {ε : ℝ} (hε : 0<ε) :
    localArea γ h ε (points V)ᶜ=0 := by
  unfold localArea weight
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply V.isOpen.measurableSet.compl]
  have he : (points V)ᶜ ∩ {z : ℂ | closedBall z ε⊆points V}=∅ := by
    ext z; constructor
    · rintro ⟨hz,hB⟩;exact (hz (hB (mem_closedBall_self hε.le))).elim
    · simp
  rw [he,measure_empty]

/-- Exact conformal change of variables on the supported test. All
functions on the target are read through the actual inverse. -/
theorem area_change {U V : Window} {γ : ℝ} (hγ : 0<γ) {F G : ℂ→ℂ}
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hO : IsOpen (F '' points V)) (hFU : F '' points V⊆points U)
    (hGc : ContinuousOn G (F '' points V)) (hGV : MapsTo G (F '' points V) (points V))
    (hGF : ∀ z∈points V,G (F z)=z) (hFG : ∀ y∈F '' points V,F (G y)=y)
    (g : Fld V) (v : ℂ→ℝ) {f : ℂ→ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hSupp : tsupport f⊆F '' points V) {ε : ℝ} (hε : 0<ε)
    (hGuard : ∀ z∈G '' tsupport f,closedBall z ε⊆points V) :
    let u := fun y=>‖deriv F (G y)‖
    let W := fun y=>quantumCircle g (G y) ε-v y-quantumQ γ*Real.log (u y)
    ∫ z,f (F z)∂localArea γ g ε =
      ∫ y in F '' points V,(f y*Real.exp (γ*v y))*qDens γ (γ^2/2) (fun y _=>W y) (ε*u y) y := by
  let O := F '' points V
  let u (y : ℂ) := ‖deriv F (G y)‖
  let W (y : ℂ) := quantumCircle g (G y) ε-v y-quantumQ γ*Real.log (u y)
  let p := (points V).piecewise (fun z=>f (F z)) (fun _=>0)
  obtain ⟨hp,hpc,hpV⟩ := N76_1.pull_test V.isOpen hd.continuousOn hGc (mapsTo_image F _) hGV hGF hFG hf hfs hSupp
  have hpK : tsupport p⊆G '' tsupport f := by
    apply closure_minimal _ ((hfs.image_of_continuousOn (hGc.mono hSupp)).isClosed)
    intro z hz
    change p z≠0 at hz
    by_cases hv : z∈points V
    · have hF : F z∈tsupport f := by
        apply subset_closure
        change f (F z)≠0
        simpa [p,hv] using hz
      exact ⟨F z,hF,hGF z hv⟩
    · exact (hz (piecewise_eq_of_notMem _ _ _ hv)).elim
  have hEq : (∫ z,f (F z)∂localArea γ g ε)=∫ z,p z∂localArea γ g ε := by
    apply integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (area_supported γ g hε)] with z hz
    exact (piecewise_eq_of_mem _ _ _ (not_not.1 hz)).symm
  rw [hEq,area_integral_guard γ g hε p (fun z hz=>hGuard z (hpK hz))]
  have hCV := integral_image_eq_integral_abs_det_fderiv_smul volume V.isOpen.measurableSet
    (fun z hz=>(hd.differentiableAt (V.isOpen.mem_nhds hz)).real_of_complex.hasFDerivAt.hasFDerivWithinAt) hi
    (fun y=>(f y*Real.exp (γ*v y))*qDens γ (γ^2/2) (fun y _=>W y) (ε*u y) y)
  rw [hCV]
  apply setIntegral_congr_fun V.isOpen.measurableSet
  intro z hz
  have hL : 0<‖deriv F z‖ := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)
  rw [smul_eq_mul,abs_det_fderiv_eq_normSq (hd.differentiableAt (V.isOpen.mem_nhds hz)),piecewise_eq_of_mem _ _ _ hz]
  unfold qDens W u
  rw [hGF z hz]
  have hbal := density_balance (a:=γ) (b:=γ^2/2) (d:=2) (Q:=quantumQ γ)
    (v:=v (F z)) (w:=quantumCircle g z ε) hε hL (area_Q hγ)
  rw [Real.rpow_two] at hbal
  calc
    _ = f (F z)*(‖deriv F z‖^2*Real.exp (γ*v (F z))*
      ((ε*‖deriv F z‖)^(γ^2/2)*Real.exp (γ*(quantumCircle g z ε-v (F z)-quantumQ γ*Real.log ‖deriv F z‖)))) := by ring
    _ = _ := by rw [hbal]

end IGBlueprint.Lib.N76_1AreaChange

#print axioms IGBlueprint.Lib.N76_1AreaChange.area_supported
#print axioms IGBlueprint.Lib.N76_1AreaChange.area_change
