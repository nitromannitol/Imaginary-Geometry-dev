import IGBlueprint.Lib.N76_1WindowRestrict
import IGBlueprint.Lib.N76_1ChartPatch
import IGBlueprint.Lib.N76_1FreeWindowPotential
import IGBlueprint.Lib.N76_1Readings

/-! The exact power and exponential Jacobian cancellation for the
quantum density, and the supported-test integrals of the actual
frozen regularized measures. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1ChartDensity
open N76_1FreeWindowCore N76_1Readings N76_1CirclePatch N76_1ReadBasics

/-- One equality works for both area and boundary length. -/
theorem density_balance {a b d Q ε L v w : ℝ} (hε : 0<ε) (hL : 0<L) (hQ : a*Q=d+b) :
    L^d*Real.exp (a*v)*((ε*L)^b*Real.exp (a*(w-v-Q*Real.log L)))=
      ε^b*Real.exp (a*w) := by
  rw [Real.rpow_def_of_pos hL,Real.rpow_def_of_pos (mul_pos hε hL),Real.rpow_def_of_pos hε,
    Real.log_mul hε.ne' hL.ne']
  repeat rw [←Real.exp_add]
  congr 1
  linear_combination -(Real.log L)*hQ

theorem area_Q {γ : ℝ} (hγ : 0<γ) : γ*quantumQ γ=2+γ^2/2 := by
  unfold quantumQ
  field_simp [hγ.ne'] <;> ring

theorem length_Q {γ : ℝ} (hγ : 0<γ) : (γ/2)*quantumQ γ=1+γ^2/4 := by
  have he := area_Q hγ
  linarith

/-- On supported tests the actual frozen area guard is invisible once
the common compact radius is small enough. -/
theorem area_integral_guard {V : Window} (γ : ℝ) (g : Fld V) {ε : ℝ} (hε : 0<ε)
    (f : ℂ→ℝ) (h : ∀ z∈tsupport f,closedBall z ε⊆points V) :
    ∫ z,f z∂localArea γ g ε = ∫ z in points V,f z*(ε^(γ^2/2)*Real.exp (γ*quantumCircle g z ε)) := by
  let w (z : ℂ) := ε^(γ^2/2)*Real.exp (γ*quantumCircle g z ε)
  have hw : Measurable w := ((Real.continuous_exp.measurable.comp
    (((measurable_quantumCircle V).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).const_mul γ))).const_mul _
  have hw0 (z : ℂ) : 0≤w z := mul_nonneg (Real.rpow_nonneg hε.le _) (Real.exp_pos _).le
  let A := {z : ℂ | closedBall z ε⊆points V}
  have hA : MeasurableSet A := by
    exact (measurable_id.prodMk measurable_const) (measurableSet_ball_inside V.isOpen)
  unfold localArea weight
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal.aemeasurable (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _),smul_eq_mul]
  have hEquiv : A.indicator (fun z=>w z*f z)=(points V).indicator (fun z=>f z*w z) := by
    funext z
    by_cases hz : z∈tsupport f
    · have ha := h z hz
      have hv := ha (mem_closedBall_self hε.le)
      simp [A,ha,hv,mul_comm,w]
    · have hfz := image_eq_zero_of_notMem_tsupport hz
      simp [hfz]
  rw [←integral_indicator hA,←integral_indicator V.isOpen.measurableSet,hEquiv]

end IGBlueprint.Lib.N76_1ChartDensity

#print axioms IGBlueprint.Lib.N76_1ChartDensity.density_balance
#print axioms IGBlueprint.Lib.N76_1ChartDensity.area_integral_guard
