import IGBlueprint.Lib.N76_1AffineRaw
import IGBlueprint.Lib.N76_1ChartGeometry

/-! One dyadic scale class simultaneously contains the actual analytic
image circle and the literal rotated affine circle. Its quantitative
comparison is uniform over the compact source patch. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1ChartScale

open N76_1CircleIndex N76_1ChartIndex N76_1AffineRaw N76_1CommonReadings

/-- The complex affine parametrization belongs to a genuine analytic
class whenever its radius, target buffer and extension bound fit. -/
theorem affine_good {U : Window} {p : Parameters} {n : ℕ} {c a : ℂ} {s : ℝ}
    (hs : 0 < s) (hsa : s≤bufferWidth p)
    (hbuffer : ∀ w∈closedBall c ‖a‖,w∈buffer U (imageBound p) (bufferWidth p))
    (hbound : ‖c‖+‖a‖*(extensionRadius p:ℝ)≤imageBound p)
    (hLow : chordBound p*(1/2:ℝ)^n≤‖a‖) :
    (affineCurve c a,s)∈analyticClass U p n := by
  have hu (u : UnitCircle) : ‖u.val‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
  refine ⟨⟨hs,hsa⟩,fun u=>?_,fun u v=>?_,fun w=>c+a*w,by fun_prop,?_,fun _=>rfl⟩
  · apply hbuffer
    change c+a*u.val∈closedBall c ‖a‖
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,hu,mul_one]
  · simp only [affineCurve_apply]
    rw [show c+a*u.val-(c+a*v.val)=a*(u.val-v.val) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right hLow (norm_nonneg _)
  · intro w hw
    exact (norm_add_le _ _).trans (by
      rw [norm_mul]
      exact (add_le_add_left (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hw) (norm_nonneg a)) _).trans hbound)

/-- A radius in its dyadic bin converts a fixed positive lower secant
bound into the required scaled lower chord bound. -/
theorem dyadic_chord_bound {m ℓ r : ℝ} (hℓ : 0<ℓ) (hm : m≤ℓ/2) {n : ℕ}
    (hr : 0<r) (hn : (1/2:ℝ)^(n+1)<r) :
    m*(1/2:ℝ)^n/r≤ℓ := by
  apply (div_le_iff₀ hr).2
  have hpow : 0≤(1/2:ℝ)^n := by positivity
  have h1 := mul_le_mul_of_nonneg_right hm hpow
  rw [pow_succ] at hn
  have h2 := mul_le_mul_of_nonneg_left hn.le hℓ.le
  linarith [show ℓ/2*(1/2:ℝ)^n=ℓ*((1/2:ℝ)^n*(1/2)) by ring]

/-- From compact chart bounds and the physical target guard at the
linearized circle, the two actual angle readings lie in the same class. -/
theorem chart_pair_good {U V : Window} {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V))
    (p : Parameters) {z : ℂ} {r ℓ : ℝ} (hr : 0<r) (hℓ : 0<ℓ) (hm : chordBound p≤ℓ/2)
    {n : ℕ} (hn : (1/2:ℝ)^(n+1)<r)
    (hB : closedBall z (r*(extensionRadius p:ℝ))⊆points V)
    (hFbound : ∀ w∈closedBall z (r*(extensionRadius p:ℝ)),‖F w‖≤imageBound p)
    (hFbuffer : ∀ w∈closedBall z r,F w∈buffer U (imageBound p) (bufferWidth p))
    (hLower : ∀ v∈closedBall z r,∀ w∈closedBall z r,ℓ*‖v-w‖≤‖F v-F w‖)
    (hDeriv : ℓ≤‖deriv F z‖)
    (hAbuffer : ∀ w∈closedBall (F z) (‖deriv F z‖*r),w∈buffer U (imageBound p) (bufferWidth p))
    (hAbound : ‖F z‖+(‖deriv F z‖*r)*(extensionRadius p:ℝ)≤imageBound p) :
    ∃ hc : closedBall z r⊆points V,
      (chartCurve hF hr.le hc,bufferWidth p)∈analyticClass U p n ∧
      (affineCurve (F z) (deriv F z*(r:ℂ)),bufferWidth p)∈analyticClass U p n := by
  have hR : 1≤(extensionRadius p:ℝ) := by unfold extensionRadius;push_cast;exact le_add_of_nonneg_right (by positivity)
  have ha : 0<bufferWidth p := by unfold bufferWidth;positivity
  have hl := dyadic_chord_bound hℓ hm hr hn
  refine ⟨(closedBall_subset_closedBall (le_mul_of_one_le_right hr.le hR)).trans hB,?_,?_⟩
  · exact chartCurve_good hF hr hR hB hFbound hFbuffer
      (fun v hv w hw=>(mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans (hLower v hv w hw)) ha le_rfl
  · have he : ‖deriv F z*(r:ℂ)‖=‖deriv F z‖*r := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    apply affine_good ha le_rfl
    · simpa only [he] using hAbuffer
    · simpa only [he] using hAbound
    · rw [he]
      exact ((div_le_iff₀ hr).1 hl).trans (mul_le_mul_of_nonneg_right hDeriv hr.le)

end IGBlueprint.Lib.N76_1ChartScale

#print axioms IGBlueprint.Lib.N76_1ChartScale.affine_good
#print axioms IGBlueprint.Lib.N76_1ChartScale.dyadic_chord_bound
#print axioms IGBlueprint.Lib.N76_1ChartScale.chart_pair_good
