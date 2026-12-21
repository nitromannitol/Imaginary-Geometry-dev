import IGBlueprint.Lib.N76_1OrdinaryRaw
import QuantumZipper.Proofs.GFF.CoordRegHarm

/-! The linearized conformal image keeps the source angle, which may be
rotated by the complex derivative. Its raw reading is exactly the
ordinary circle at the norm of that derivative times the source radius. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory QuantumZipper Complex
open scoped Classical

namespace IGBlueprint.Lib.N76_1AffineRaw

open N76_1CircleIndex N76_1ZeroWidth N76_1OrdinaryRaw N76_1CommonReadings N76_1CirclePatch
  N76_1CircleRead N76_1TargetSmooth N76_1ChartIndex

/-- The exact complex affine image of the original uniform angle. -/
def affineCurve (c a : ℂ) : CurveIndex :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u=>c+a*u.val,by fun_prop⟩

theorem affineCurve_apply (c a : ℂ) (u : UnitCircle) : affineCurve c a u=c+a*u.val := rfl

/-- Integrating a continuous function over the affine angular image
is the ordinary circle average of radius equal to the coefficient norm. -/
theorem affine_average {f : ℂ→ℝ} (hf : Measurable f) (c a : ℂ) :
    (∫ u,f (c+a*u)∂circleUnif 0 1)=Real.circleAverage f c ‖a‖ := by
  rw [CoordReg.integral_circleUnif_eq_circleAverage (hf.comp (measurable_const.add (measurable_const.mul measurable_id)))]
  conv_lhs => rw [Real.circleAverage_def]
  conv_rhs => rw [Real.circleAverage_eq_integral_add (Complex.arg a)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  congr 1
  simp only [circleMap,ofReal_one,one_mul,zero_add]
  rw [show ((θ+Complex.arg a:ℝ):ℂ)*Complex.I=(θ:ℂ)*Complex.I+(Complex.arg a:ℂ)*Complex.I by push_cast;ring,
    Complex.exp_add]
  calc
    c+a*Complex.exp ((θ:ℂ)*Complex.I)=c+(‖a‖:ℂ)*Complex.exp ((Complex.arg a:ℂ)*Complex.I)*Complex.exp ((θ:ℂ)*Complex.I) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by ring

/-- The actual target smoothing of the rotated affine circle equals the
ordinary literal mollified circle at the same physical radius. -/
theorem affine_kernel (c a : ℂ) (s : ℝ) :
    targetKernel s ((circleUnif 0 1).map (circleEval (affineCurve c a,s)))=circleKernel s (c,‖a‖) := by
  funext z
  unfold targetKernel
  rw [integral_map (measurable_circleEval (affineCurve c a,s)).aemeasurable
    ((scaledBump_smooth s).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
  have he : (∫ u,scaledBump s (z-circleEval (affineCurve c a,s) u)∂circleUnif 0 1)=
      ∫ u,scaledBump s (z-(c+a*u))∂circleUnif 0 1 := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ u∂circleUnif 0 1,‖u‖=1 by simpa using CircleMV.ae_circleUnif 0 1] with u hu
    let v : UnitCircle := ⟨u,by simpa [mem_sphere,dist_zero_right] using hu⟩
    change scaledBump s (z-circleEval (affineCurve c a,s) v.val)=_
    rw [circleEval_coe]
    rfl
  rw [he,affine_average ((scaledBump_smooth s).continuous.comp (continuous_const.sub continuous_id)).measurable]
  rfl

/-- The canonical zero-width read is invariant under the rotation of the
source angle; it keeps the actual ordinary frozen read on the event. -/
theorem affine_raw_eq {U : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty) (hg : Common U g)
    (c a : ℂ) (hB : (c,‖a‖)∈circleDomain U) :
    rawRead g (affineCurve c a)=quantumCircle g c ‖a‖ := by
  unfold rawRead
  apply Tendsto.limUnder_eq
  apply ((common_ordinary_raw hUc hg).2 c ‖a‖ hB).congr
  intro n
  unfold smoothRead
  rw [affine_kernel]
  rfl

/-- When a true analytic image circle and its linearization belong to
the same dyadic class, the common event compares the raw reading with
the ordinary physical reading with the exact exponentially small error. -/
theorem raw_chart_comparison {U V : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty) (hg : Common U g)
    (p : Parameters) : ∃ M : ℝ,0<M ∧ ∀ n : ℕ,∀ {F : ℂ→ℂ}
    (hF : DifferentiableOn ℂ F (points V)) {z : ℂ} {r : ℝ} (hr : 0≤r)
    (hB : closedBall z r⊆points V) {s t : ℝ},
    let c := chartCurve hF hr hB
    let d := affineCurve (F z) (deriv F z*(r:ℂ))
    (c,s)∈analyticClass U p n→(d,t)∈analyticClass U p n→
    (F z,‖deriv F z*(r:ℂ)‖)∈circleDomain U→
    (∀ u : UnitCircle,‖F (z+r • u.val)-(F z+deriv F z*(r • u.val))‖≤
      (comparisonFactor p-2)*(1/2:ℝ)^(2*n))→
    dist (rawRead g c) (quantumCircle g (F z) ‖deriv F z*(r:ℂ)‖)≤
      2*(M*(15/16:ℝ)^n/(1-15/16))+M*(15/16:ℝ)^n := by
  obtain ⟨M,hM,hmod⟩ := common_raw_modulus hg p
  refine ⟨M,hM,fun n F hF z r hr hB s t=>?_⟩
  intro c d hc hd hcircle hclose
  rw [←affine_raw_eq hUc hg _ _ hcircle]
  apply hmod n c d s t hc hd
  have hnonneg : 0≤(comparisonFactor p-2)*(1/2:ℝ)^(2*n) := by
    apply mul_nonneg _ (by positivity)
    unfold comparisonFactor
    linarith [Nat.cast_nonneg (α:=ℝ) (p 3)]
  apply (BoundedContinuousFunction.dist_le hnonneg).2
  intro u
  change dist (F (z+r • u.val)) (F z+(deriv F z*(r:ℂ))*u.val)≤_
  rw [dist_eq_norm]
  simpa only [Complex.real_smul,mul_assoc] using hclose u

end IGBlueprint.Lib.N76_1AffineRaw

#print axioms IGBlueprint.Lib.N76_1AffineRaw.affineCurve
#print axioms IGBlueprint.Lib.N76_1AffineRaw.affineCurve_apply
#print axioms IGBlueprint.Lib.N76_1AffineRaw.affine_average
#print axioms IGBlueprint.Lib.N76_1AffineRaw.affine_kernel
#print axioms IGBlueprint.Lib.N76_1AffineRaw.affine_raw_eq
#print axioms IGBlueprint.Lib.N76_1AffineRaw.raw_chart_comparison
