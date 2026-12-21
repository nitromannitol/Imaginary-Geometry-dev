import IGBlueprint.Lib.N76_1TargetBuffer
import IGBlueprint.Lib.N76_1ProbeMass
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! A metric image-circle index keeps the original unit-angle geometry
and positive target smoothing width. Every admitted width and curve has
its genuine test in a common compact target buffer. -/

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory Topology QuantumZipper
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1CircleIndex

open N76_1CircleRead N76_1TargetSmooth N76_1TargetBuffer

abbrev UnitCircle := ↥(sphere (0:ℂ) 1)
abbrev CircleIndex := (BoundedContinuousFunction UnitCircle ℂ)×ℝ

/-- The Borel extension used only to push the unit-circle measure. -/
def circleEval (x : CircleIndex) : ℂ→ℂ :=
    Function.extend (Subtype.val : UnitCircle→ℂ) x.1 (fun _=>0)

theorem circleEval_coe (x : CircleIndex) (u : UnitCircle) : circleEval x u.val=x.1 u :=
  Subtype.val_injective.extend_apply _ _ _

theorem measurable_circleEval (x : CircleIndex) : Measurable (circleEval x) :=
  (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_extend
    x.1.continuous.measurable measurable_const

/-- The compact set of possible curve points with a uniform target
buffer. The definition also works when the target is the whole plane. -/
def buffer (U : Window) (B a : ℝ) : Set ℂ :=
    closedBall 0 B ∩ ⋂ w : ↥((points U)ᶜ),{z | 2*a≤dist z w.val}

theorem isCompact_buffer (U : Window) (B a : ℝ) : IsCompact (buffer U B a) := by
  apply (isCompact_closedBall (0:ℂ) B).of_isClosed_subset
  · exact isClosed_closedBall.inter (isClosed_iInter fun w=>isClosed_le continuous_const (continuous_id.dist continuous_const))
  · exact inter_subset_left

theorem buffer_sum_inside (U : Window) (B : ℝ) {a s : ℝ} (ha : 0<a) (hs : s≤a) :
    (fun p : ℂ × ℂ=>p.1+p.2) '' (buffer U B a×ˢclosedBall 0 s)⊆points U := by
  rintro _ ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
  by_contra hn
  have h := mem_iInter.1 hz.2 ⟨z+u,hn⟩
  change 2*a≤dist z (z+u) at h
  rw [dist_eq_norm,show z-(z+u)=-u by abel,norm_neg] at h
  have h' : ‖u‖ ≤ s := by simpa [mem_closedBall,dist_zero_right] using hu
  linarith

/-- The analytic class of actual positive-width indices at a given
shrinking-circle scale. The radius of holomorphic extension is fixed. -/
def good (U : Window) (R B a m : ℝ) (n : ℕ) : Set CircleIndex :=
    {x | (0<x.2 ∧ x.2≤a) ∧ (∀ u : UnitCircle,x.1 u∈buffer U B a) ∧
      (∀ u v : UnitCircle,m*(1/2:ℝ)^n*‖u.val-v.val‖≤‖x.1 u-x.1 v‖) ∧
      ∃ F : ℂ→ℂ,DifferentiableOn ℂ F (closedBall 0 R) ∧
        (∀ z∈closedBall 0 R,‖F z‖≤B) ∧ ∀ u : UnitCircle,F u.val=x.1 u}

/-- The actual pushforward of the source angle is supported on the
common compact buffer, simultaneously for every positive-width index. -/
theorem ae_eval_buffer {U : Window} {R B a m : ℝ} {n : ℕ} {x : CircleIndex}
    (hx : x∈good U R B a m n) : ∀ᵐ z∂(circleUnif 0 1).map (circleEval x),z∈buffer U B a := by
  apply (ae_map_iff (μ:=circleUnif 0 1) (p:=fun z=>z∈buffer U B a) (measurable_circleEval x).aemeasurable (isCompact_buffer U B a).isClosed.measurableSet).2
  filter_upwards [show ∀ᵐ z∂circleUnif 0 1,‖z‖=1 by simpa using CircleMV.ae_circleUnif 0 1] with z hz
  let u : UnitCircle := ⟨z,by simpa [mem_sphere,dist_zero_right] using hz⟩
  change circleEval x u.val∈buffer U B a
  rw [circleEval_coe]
  exact hx.2.1 u

/-- The original positive-width index yields an actual smooth compact
probability test in the target window. -/
def test {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0<a) (x : good U R B a m n) : Test U := by
  let μ := (circleUnif 0 1).map (circleEval x.val)
  letI : IsProbabilityMeasure μ := inferInstance
  exact targetTest x.property.1.1 μ (isCompact_buffer U B a) (ae_eval_buffer x.property)
    (buffer_sum_inside U B ha x.property.1.2)

theorem test_apply {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0<a)
    (x : good U R B a m n) (z : ℂ) :
    test ha x z=targetKernel x.val.2 ((circleUnif 0 1).map (circleEval x.val)) z := rfl

end IGBlueprint.Lib.N76_1CircleIndex

#print axioms IGBlueprint.Lib.N76_1CircleIndex.UnitCircle
#print axioms IGBlueprint.Lib.N76_1CircleIndex.CircleIndex
#print axioms IGBlueprint.Lib.N76_1CircleIndex.circleEval
#print axioms IGBlueprint.Lib.N76_1CircleIndex.circleEval_coe
#print axioms IGBlueprint.Lib.N76_1CircleIndex.measurable_circleEval
#print axioms IGBlueprint.Lib.N76_1CircleIndex.buffer
#print axioms IGBlueprint.Lib.N76_1CircleIndex.isCompact_buffer
#print axioms IGBlueprint.Lib.N76_1CircleIndex.buffer_sum_inside
#print axioms IGBlueprint.Lib.N76_1CircleIndex.good
#print axioms IGBlueprint.Lib.N76_1CircleIndex.ae_eval_buffer
#print axioms IGBlueprint.Lib.N76_1CircleIndex.test
#print axioms IGBlueprint.Lib.N76_1CircleIndex.test_apply
