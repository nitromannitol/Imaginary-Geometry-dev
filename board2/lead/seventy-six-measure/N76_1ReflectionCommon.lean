import IGBlueprint.Lib.N76_1CommonReadings
import IGBlueprint.Lib.N76_1ReflectionRead
import IGBlueprint.Lib.N76_1ChartIndex

/-! The original disk event is also the common analytic-reading event
for its exact reflected distribution. Conjugating the target and the
source angle together stays in the same holomorphic class, with the
same supremum metric. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory QuantumZipper Complex Asymptotics
open scoped ComplexConjugate Classical ENNReal

namespace IGBlueprint.Lib.N76_1ReflectionCommon
open N76_1CircleIndex N76_1CommonReadings N76_1ZeroWidth N76_1ChartIndex
open N76_1Reflection N76_1ReflectionRead N76_1CircleRead N76_1TargetSmooth

def conjUnit (u : UnitCircle) : UnitCircle :=
  ⟨conj u.val,by simpa only [mem_sphere,dist_zero_right,norm_conj] using u.property⟩

theorem conjUnit_continuous : Continuous conjUnit := continuous_star.comp continuous_subtype_val |>.subtype_mk _

def conjCurve (c : CurveIndex) : CurveIndex :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u=>conj (c (conjUnit u)),continuous_star.comp (c.continuous.comp conjUnit_continuous)⟩

theorem conjCurve_apply (c : CurveIndex) (u : UnitCircle) : conjCurve c u=conj (c (conjUnit u)) := rfl

theorem conjCurve_involutive (c : CurveIndex) : conjCurve (conjCurve c)=c := by
  ext u
  simp only [conjCurve_apply,conjUnit,conj_conj]

theorem conjCurve_isometry : Isometry conjCurve := by
  have hle (c d : CurveIndex) : dist (conjCurve c) (conjCurve d)≤dist c d := by
    apply (BoundedContinuousFunction.dist_le (dist_nonneg : 0≤dist c d)).2
    intro u
    rw [conjCurve_apply,conjCurve_apply,dist_conj_conj]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  apply Isometry.of_dist_eq
  intro c d
  apply le_antisymm (hle c d)
  simpa only [conjCurve_involutive] using hle (conjCurve c) (conjCurve d)

def reflectIndex (p : CircleIndex) : CircleIndex := (conjCurve p.1,p.2)

theorem reflectIndex_isometry : Isometry reflectIndex := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Prod.dist_eq,Prod.dist_eq,show (reflectIndex x).1=conjCurve x.1 from rfl,
    show (reflectIndex y).1=conjCurve y.1 from rfl,conjCurve_isometry.dist_eq]
  rfl

/-- Simultaneous conjugation preserves holomorphic differentiability
within the actual closed disk, including its boundary. -/
theorem conj_conj_differentiable {F : ℂ→ℂ} {R : ℝ} (hF : DifferentiableOn ℂ F (closedBall 0 R)) :
    DifferentiableOn ℂ (fun z=>conj (F (conj z))) (closedBall 0 R) := by
  intro z hz
  have hz' : conj z∈closedBall (0:ℂ) R := by simpa only [mem_closedBall,dist_zero_right,norm_conj] using hz
  let a := derivWithin F (closedBall 0 R) (conj z)
  have ha : HasDerivWithinAt F a (closedBall 0 R) (conj z) := (hF (conj z) hz').hasDerivWithinAt
  have hT : Tendsto conj (𝓝[closedBall (0:ℂ) R] z) (𝓝[closedBall (0:ℂ) R] (conj z)) :=
    continuous_star.continuousWithinAt.tendsto_nhdsWithin (fun w hw=>by simpa only [mem_closedBall,dist_zero_right,norm_conj] using hw)
  have hl := (ha.isLittleO.comp_tendsto hT).norm_norm
  refine (HasDerivWithinAt.of_isLittleO (f':=conj a) ?_).differentiableWithinAt
  apply IsLittleO.of_norm_norm
  simpa only [Function.comp_apply,smul_eq_mul,←map_sub,←map_mul,conj_conj,norm_conj] using hl

theorem buffer_conj {B a : ℝ} {z : ℂ} (hz : z∈buffer dWin B a) : conj z∈buffer dWin B a := by
  refine ⟨by simpa only [mem_closedBall,dist_zero_right,norm_conj] using hz.1,mem_iInter.2 ?_⟩
  intro y
  have hy : conj y.val∉points dWin := fun h=>y.property (by simpa only [conj_conj] using disk_conj h)
  change 2*a≤dist (conj z) y.val
  rw [dist_conj_comm]
  exact mem_iInter.1 hz.2 ⟨conj y.val,hy⟩

/-- Reflection maps each exact countable analytic class to itself. -/
theorem reflect_good (p : Parameters) (n : ℕ) : MapsTo reflectIndex (analyticClass dWin p n) (analyticClass dWin p n) := by
  intro x hx
  obtain ⟨hS,hB,hLow,F,hF,hU,hEq⟩ := hx
  refine ⟨hS,fun u=>buffer_conj (hB (conjUnit u)),?_,fun z=>conj (F (conj z)),conj_conj_differentiable hF,?_,?_⟩
  · intro u v
    change chordBound p*(1/2:ℝ)^n*‖u.val-v.val‖≤‖conj (x.1 (conjUnit u))-conj (x.1 (conjUnit v))‖
    rw [←map_sub,norm_conj]
    simpa only [conjUnit,←map_sub,norm_conj] using hLow (conjUnit u) (conjUnit v)
  · intro z hz
    rw [norm_conj]
    exact hU _ (by simpa only [mem_closedBall,dist_zero_right,norm_conj] using hz)
  · intro u
    change conj (F (conj u.val))=conj (x.1 (conjUnit u))
    rw [←hEq (conjUnit u)]
    rfl

/-- The literal reflected test equals the test of the reflected index.
Uniform source angle and radial smoothing both preserve conjugation. -/
theorem reflect_test (p : Parameters) (n : ℕ) (x : analyticClass dWin p n) :
    conjTest disk_conj (test (by unfold bufferWidth;positivity) x)=
      test (by unfold bufferWidth;positivity) ⟨reflectIndex x.val,reflect_good p n x.property⟩ := by
  let y := reflectIndex x.val
  have hY : y∈analyticClass dWin p n := reflect_good p n x.property
  ext z
  change test (by unfold bufferWidth;positivity) x (conj z)=test (by unfold bufferWidth;positivity) ⟨y,hY⟩ z
  rw [test_apply,test_apply]
  unfold targetKernel
  rw [integral_map (measurable_circleEval x.val).aemeasurable (by fun_prop),
    integral_map (measurable_circleEval y).aemeasurable (by fun_prop)]
  have hF : Measurable (fun w=>scaledBump x.val.2 (conj z-circleEval x.val w)) :=
    (scaledBump_smooth x.property.1.1).continuous.measurable.comp (measurable_const.sub (measurable_circleEval x.val))
  rw [←K3.integral_circleUnif_conj (t:=0) (r:=1) hF]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ v∂circleUnif 0 1,‖v‖=1 by simpa using CircleMV.ae_circleUnif 0 1] with v hv
  let u : UnitCircle := ⟨v,by simpa [mem_sphere,dist_zero_right] using hv⟩
  change scaledBump x.val.2 (conj z-circleEval x.val (conj u.val))=scaledBump y.2 (z-circleEval y u.val)
  rw [show conj u.val=(conjUnit u).val from rfl,circleEval_coe,circleEval_coe]
  change scaledBump x.val.2 (conj z-x.val.1 (conjUnit u))=scaledBump x.val.2 (z-conj (x.val.1 (conjUnit u)))
  rw [←show conj (z-conj (x.val.1 (conjUnit u)))=conj z-x.val.1 (conjUnit u) by simp [map_sub,conj_conj],bump_conj]

/-- The whole reflected disk is governed by the very same countable
analytic-class certificate, with only its deterministic modulus doubled. -/
theorem reflected_common {g : Fld dWin} (hg : Common dWin g) : Common dWin (reflectedDisk g) := by
  intro p
  obtain ⟨M,hM,hExt⟩ := hg p
  refine ⟨2*M,by positivity,fun n=>?_⟩
  obtain ⟨A,hA,hRead,hMod⟩ := hExt n
  have hC : MapsTo reflectIndex (closure (analyticClass dWin p n)) (closure (analyticClass dWin p n)) :=
    (reflect_good p n).closure reflectIndex_isometry.continuous
  let R (x : closure (analyticClass dWin p n)) : closure (analyticClass dWin p n) := ⟨reflectIndex x,hC x.property⟩
  have hR : Isometry R := Isometry.of_dist_eq fun x y=>reflectIndex_isometry.dist_eq x.val y.val
  let B (x : closure (analyticClass dWin p n)) := (A x+A (R x))/Real.sqrt 2
  refine ⟨B,(hA.add (hA.comp hR.uniformContinuous)).div_const _,?_,?_⟩
  · intro x
    unfold B
    change (A ⟨x.val,subset_closure x.property⟩+A ⟨reflectIndex x.val,_⟩)/Real.sqrt 2=_
    rw [hRead x,hRead ⟨reflectIndex x.val,reflect_good p n x.property⟩]
    have he : reflectedDisk g (test (by unfold bufferWidth;positivity) x)=
        (g (test (by unfold bufferWidth;positivity) x)+g (conjTest disk_conj (test (by unfold bufferWidth;positivity) x)))/Real.sqrt 2 :=
      reflected_choice_apply disk_conj g _
    rw [he,reflect_test]
  · intro x y hxy
    have h1 := hMod x y hxy
    have h2 := hMod (R x) (R y) (by rw [hR.dist_eq];exact hxy)
    let C := 2*(M*(15/16:ℝ)^n/(1-15/16))+M*(15/16:ℝ)^n
    have hC0 : 0≤C := by unfold C;positivity
    have hBound : dist (B x) (B y)≤2*C := by
      unfold B
      rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos (Real.sqrt_pos.2 (by norm_num)),
        show A x+A (R x)-(A y+A (R y))=(A x-A y)+(A (R x)-A (R y)) by ring]
      have hAbs := abs_add_le (A x-A y) (A (R x)-A (R y))
      rw [Real.dist_eq] at h1 h2
      apply (div_le_div_of_nonneg_right hAbs (Real.sqrt_nonneg _)).trans
      have hS : 1≤Real.sqrt 2 := by norm_num
      exact (div_le_self (by positivity) hS).trans (by change |A x-A y|+|A (R x)-A (R y)|≤2*C;linarith)
    exact hBound.trans (by unfold C;ring_nf;exact le_rfl)

end IGBlueprint.Lib.N76_1ReflectionCommon

#print axioms IGBlueprint.Lib.N76_1ReflectionCommon.reflect_good
#print axioms IGBlueprint.Lib.N76_1ReflectionCommon.reflect_test
#print axioms IGBlueprint.Lib.N76_1ReflectionCommon.reflected_common
