import IGBlueprint.Lib.N76_1RealChart
import IGBlueprint.Lib.N76_1ChartDensity

/-! The actual regularized length measure is supported on its real
interval. Its guarded integral transforms by the absolute real
Jacobian, which equals the modulus of the holomorphic derivative. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N76_1LengthChange
open N76_1FreeWindowCore N76_1ChartDensity N76_1Readings N76_1ReadBasics N76_1RealChart

theorem length_supported {V : Window} (γ : ℝ) (J : Set ℝ) (hJ : IsOpen J) (g : Fld V) (ε : ℝ) :
    localLength γ J g ε Jᶜ=0 := by
  unfold localLength weight
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply hJ.measurableSet.compl]
  have he : Jᶜ∩{x∈J | closedBall (x:ℂ) ε⊆points V}=∅ := by ext x;simp;tauto
  rw [he,measure_empty]

/-- The actual length guard has no effect on a test supported in the
real interval with all its complex disks inside the source window. -/
theorem length_integral_guard {V : Window} (γ : ℝ) {J : Set ℝ} (hJ : IsOpen J) (g : Fld V)
    {ε : ℝ} (hε : 0<ε) (f : ℝ→ℝ) (hSupp : tsupport f⊆J)
    (h : ∀ x∈tsupport f,closedBall (x:ℂ) ε⊆points V) :
    ∫ x,f x∂localLength γ J g ε = ∫ x in J,f x*(ε^(γ^2/4)*Real.exp (γ*quantumCircle g (x:ℂ) ε/2)) := by
  let w (x : ℝ) := ε^(γ^2/4)*Real.exp (γ*quantumCircle g (x:ℂ) ε/2)
  have hw : Measurable w := ((Real.continuous_exp.measurable.comp
    ((((measurable_quantumCircle V).comp (measurable_const.prodMk (Complex.continuous_ofReal.measurable.prodMk measurable_const))).const_mul γ).div_const 2))).const_mul _
  have hw0 (x : ℝ) : 0≤w x := mul_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le
  let A := {x∈J | closedBall (x:ℂ) ε⊆points V}
  have hA : MeasurableSet A := hJ.measurableSet.inter
    ((Complex.continuous_ofReal.measurable.prodMk measurable_const) (measurableSet_ball_inside V.isOpen))
  unfold localLength weight
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal.aemeasurable (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _),smul_eq_mul]
  have hEquiv : A.indicator (fun x=>w x*f x)=J.indicator (fun x=>f x*w x) := by
    funext x
    by_cases hx : x∈tsupport f
    · have ha := h x hx
      have hj := hSupp hx
      simp [A,ha,hj,mul_comm,w]
    · have hf := image_eq_zero_of_notMem_tsupport hx
      simp [hf]
  rw [←integral_indicator hA,←integral_indicator hJ.measurableSet,hEquiv]

/-- Exact one-dimensional change of variables with the same test,
chart, and original reflected-field density. -/
theorem length_change {V : Window} {γ : ℝ} (hγ : 0<γ) {J : Set ℝ} (hJ : IsOpen J)
    {f G : ℝ→ℝ} {F : ℂ→ℂ} (hF : ∀ t∈J,(t:ℂ)∈points V ∧ F (t:ℂ)=(f t:ℂ))
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hGc : ContinuousOn G (f '' J)) (hGJ : MapsTo G (f '' J) J)
    (hGF : ∀ t∈J,G (f t)=t) (hFG : ∀ y∈f '' J,f (G y)=y)
    (g : Fld V) {p : ℝ→ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hSupp : tsupport p⊆f '' J) {ε : ℝ} (hε : 0<ε)
    (hGuard : ∀ t∈G '' tsupport p,closedBall (t:ℂ) ε⊆points V) :
    let u := fun y=>‖deriv F (G y:ℂ)‖
    let Z := fun y=>quantumCircle g (G y:ℂ) ε-quantumQ γ*Real.log (u y)
    ∫ t,p (f t)∂localLength γ J g ε =
      ∫ y in f '' J,p y*qDens (γ/2) (γ^2/4) (fun y _=>Z y) (ε*u y) y := by
  let u (y:ℝ) := ‖deriv F (G y:ℂ)‖
  let Z (y:ℝ) := quantumCircle g (G y:ℂ) ε-quantumQ γ*Real.log (u y)
  let q := J.piecewise (fun t=>p (f t)) (fun _=>0)
  have hDer := real_derivatives hJ hF hd hi
  have hfc : ContinuousOn f J := fun t ht=>(hDer t ht).1.continuousAt.continuousWithinAt
  have hfi : InjOn f J := by
    intro a ha b hb he
    rw [←hGF a ha,←hGF b hb,he]
  obtain ⟨hq,hqc,hqJ⟩ := N76_1.pull_test hJ hfc hGc (mapsTo_image f J) hGJ hGF hFG hp hpc hSupp
  have hqK : tsupport q⊆G '' tsupport p := by
    apply closure_minimal _ ((hpc.image_of_continuousOn (hGc.mono hSupp)).isClosed)
    intro t ht
    change q t≠0 at ht
    by_cases hj : t∈J
    · have hft : f t∈tsupport p := by apply subset_closure;change p (f t)≠0;simpa [q,hj] using ht
      exact ⟨f t,hft,hGF t hj⟩
    · exact (ht (piecewise_eq_of_notMem _ _ _ hj)).elim
  have hEq : (∫ t,p (f t)∂localLength γ J g ε)=∫ t,q t∂localLength γ J g ε := by
    apply integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (length_supported γ J hJ g ε)] with t ht
    exact (piecewise_eq_of_mem _ _ _ (not_not.1 ht)).symm
  rw [hEq,length_integral_guard γ hJ g hε q hqJ (fun t ht=>hGuard t (hqK ht))]
  rw [integral_image_eq_integral_abs_deriv_smul hJ.measurableSet
    (fun t ht=>(hDer t ht).1.hasDerivWithinAt) hfi
    (fun y=>p y*qDens (γ/2) (γ^2/4) (fun y _=>Z y) (ε*u y) y)]
  apply setIntegral_congr_fun hJ.measurableSet
  intro t ht
  rw [smul_eq_mul,(hDer t ht).2.1,piecewise_eq_of_mem _ _ _ ht]
  have hL : 0<‖deriv F (t:ℂ)‖ := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi (hF t ht).1)
  unfold qDens Z u
  rw [hGF t ht]
  have hb := density_balance (a:=γ/2) (b:=γ^2/4) (d:=1) (Q:=quantumQ γ)
    (v:=0) (w:=quantumCircle g (t:ℂ) ε) hε hL (length_Q hγ)
  rw [Real.rpow_one,mul_zero,Real.exp_zero,mul_one,sub_zero] at hb
  calc
    _ = p (f t)*(ε^(γ^2/4)*Real.exp ((γ/2)*quantumCircle g (t:ℂ) ε)) := by ring_nf
    _ = p (f t)*(‖deriv F (t:ℂ)‖*((ε*‖deriv F (t:ℂ)‖)^(γ^2/4)*Real.exp ((γ/2)*(quantumCircle g (t:ℂ) ε-quantumQ γ*Real.log ‖deriv F (t:ℂ)‖)))) := by rw [hb]
    _ = _ := by ring

end IGBlueprint.Lib.N76_1LengthChange

#print axioms IGBlueprint.Lib.N76_1LengthChange.length_supported
#print axioms IGBlueprint.Lib.N76_1LengthChange.length_integral_guard
#print axioms IGBlueprint.Lib.N76_1LengthChange.length_change
