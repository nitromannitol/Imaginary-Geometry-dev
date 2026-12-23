import IGBlueprint.Lib.N11_4KeyData
import IGBlueprint.Lib.N11_4MiddleTest
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 11.4: the closed set cut out for the alternative chord of the middle comparison

The reference chord of the middle does not see the path before the box. It lives off the two flanks,
a completion up to `v` fixed once for the label, and the recorded crossing from `v` to `w`. The
completion is a fixed curve `R` followed by the piece of `v` up to the start of the crossing. The set
depends on the record only, is closed, and meets open sets measurably, which is what
`exists_borel_chart` asks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The coordinate along `v` of a point of the box. -/
def vHeight (B : EndBox) (p : Sph) : ℝ :=
  open Classical in if p ∈ B.area then (invFunOn B.F EndBox.frame p).im else 0

/-- The point of `v` at the fraction `u` from the height `s` to the height `t`. -/
def vPoint (B : EndBox) (s t u : ℝ) : Sph :=
  B.F ⟨0, max (-4) (min 4 ((1 - u) * s + u * t))⟩

/-- The piece of `v` between two heights. -/
def vSeg (B : EndBox) (s t : ℝ) : Set Sph := vPoint B s t '' Icc 0 1

theorem isCompact_frame : IsCompact EndBox.frame := by
  have e : EndBox.frame = Icc (-4 : ℝ) 5 ×ℂ Icc (-4) 4 := by
    ext z
    simp only [EndBox.frame, mem_ofPred_eq, mem_reProdIm, abs_le, mem_Icc]
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem vPoint_mem_frame (s t u : ℝ) :
    (⟨0, max (-4) (min 4 ((1 - u) * s + u * t))⟩ : ℂ) ∈ EndBox.frame := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_vPoint {B : EndBox} (hB : B.valid) :
    Continuous fun q : (ℝ × ℝ) × ℝ => vPoint B q.1.1 q.1.2 q.2 := by
  have h : Continuous fun q : (ℝ × ℝ) × ℝ =>
      (⟨0, max (-4) (min 4 ((1 - q.2) * q.1.1 + q.2 * q.1.2))⟩ : ℂ) := by
    have e : (fun q : (ℝ × ℝ) × ℝ =>
        (⟨0, max (-4) (min 4 ((1 - q.2) * q.1.1 + q.2 * q.1.2))⟩ : ℂ)) =
        fun q => equivRealProdCLM.symm (0, max (-4) (min 4 ((1 - q.2) * q.1.1 + q.2 * q.1.2))) := by
      funext q
      apply Complex.ext <;> simp
    rw [e]
    exact equivRealProdCLM.symm.continuous.comp (by fun_prop)
  exact hB.1.comp_continuous h fun q => vPoint_mem_frame _ _ _

theorem isCompact_vSeg {B : EndBox} (hB : B.valid) (s t : ℝ) : IsCompact (vSeg B s t) :=
  isCompact_Icc.image ((continuous_vPoint hB).comp (by fun_prop :
    Continuous fun u : ℝ => ((s, t), u)))

theorem isOpen_vSeg_meets {B : EndBox} (hB : B.valid) {V : Set Sph} (hV : IsOpen V) :
    IsOpen {q : ℝ × ℝ | (vSeg B q.1 q.2 ∩ V).Nonempty} := by
  have e : {q : ℝ × ℝ | (vSeg B q.1 q.2 ∩ V).Nonempty} =
      ⋃ u ∈ Icc (0 : ℝ) 1, {q : ℝ × ℝ | vPoint B q.1 q.2 u ∈ V} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, vSeg]
    constructor
    · rintro ⟨p, ⟨u, hu, rfl⟩, hp⟩
      exact ⟨u, hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact ⟨_, ⟨u, hu, rfl⟩, hp⟩
  rw [e]
  exact isOpen_biUnion fun u _ => hV.preimage ((continuous_vPoint hB).comp (by fun_prop :
    Continuous fun q : ℝ × ℝ => (q, u)))

theorem measurable_vHeight {B : EndBox} (hB : B.valid) : Measurable (vHeight B) := by
  classical
  have hA : IsClosed B.area := (isCompact_frame.image_of_continuousOn hB.1).isClosed
  have hc : ContinuousOn (fun p => (invFunOn B.F EndBox.frame p).im) B.area := by
    refine continuous_im.comp_continuousOn (continuousOn_iff_isClosed.2 fun S hS => ?_)
    refine ⟨B.F '' (EndBox.frame ∩ S),
      ((isCompact_frame.inter_right hS).image_of_continuousOn
        (hB.1.mono inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, ⟨z, hz, rfl⟩⟩
      refine ⟨⟨_, ⟨hz, ?_⟩, rfl⟩, mem_image_of_mem _ hz⟩
      rw [mem_preimage, hB.2.1.leftInvOn_invFunOn hz] at hp
      exact hp
    · rintro ⟨⟨z, ⟨hz, hzS⟩, rfl⟩, -⟩
      refine ⟨?_, mem_image_of_mem _ hz⟩
      rwa [mem_preimage, hB.2.1.leftInvOn_invFunOn hz]
  exact hc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hA.measurableSet

/-- What is cut out in the coordinates of the box: the completion `R`, the piece of `v` from its end
to the start of the crossing `x`, and the crossing. -/
def midBase (B : EndBox) (R x : Curve) : Set Sph :=
  R.trace ∪ vSeg B (vHeight B R.finish) (vHeight B x.start) ∪ x.trace

/-- The set cut out for the record `z = ((D₀, D₁), flanks, crossing)`. -/
def midCut (e : End) (off : ℝ) (B : EndBox) (R : Curve) (z : (ℝ × ℝ) × Key) : Set Sph :=
  halfᶜ ∪ (⋃ t, (z.2.1 t).trace) ∪
    dilation (Real.exp (e.sign * (z.1.1 + off))) '' midBase B R z.2.2

theorem isClosed_midCut (e : End) (off : ℝ) {B : EndBox} (hB : B.valid) (R : Curve)
    (z : (ℝ × ℝ) × Key) : IsClosed (midCut e off B R z) := by
  have : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have ht : ∀ c : Curve, IsClosed c.trace := fun c =>
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed
  refine (N17_2Far.isOpen_half.isClosed_compl.union
    (isClosed_iUnion_of_finite fun t => ht _)).union ?_
  exact (Lib.N14_2.dilationHomeo (Real.exp_pos _)).isClosedMap _
    (((ht _).union (isCompact_vSeg hB _ _).isClosed).union (ht _))

/-- Meeting `V` after the dilation of height `h` is measurable in the height and the curve. -/
theorem measurableSet_dil_trace_meets (e : End) {V : Set Sph} (hV : IsOpen V) {α : Type}
    [MeasurableSpace α] {h : α → ℝ} {a : α → Curve} (hh : Measurable h) (ha : Measurable a) :
    MeasurableSet {p | (dilation (Real.exp (e.sign * h p)) '' (a p).trace ∩ V).Nonempty} := by
  have key : ∀ p, (zoomEnd e (-(h p)) (a p)).trace =
      dilation (Real.exp (e.sign * h p)) '' (a p).trace := fun p => by
    have e1 : Real.exp (-(e.sign * -(h p))) = Real.exp (e.sign * h p) := by
      rw [mul_neg, neg_neg]
    show ((a p).map (dilation (Real.exp (-(e.sign * -(h p)))))).trace = _
    rw [e1]
    exact Lib.N30_2Trace.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))
  simp only [← key]
  exact (measurableSet_trace_meets hV).preimage (measurable_zoom_comp e hh.neg ha)

theorem measurableSet_midCut_meets (e : End) (off : ℝ) {B : EndBox} (hB : B.valid) (R : Curve)
    {V : Set Sph} (hV : IsOpen V) :
    MeasurableSet {z : (ℝ × ℝ) × Key | (midCut e off B R z ∩ V).Nonempty} := by
  have : Countable Side :=
    Function.Surjective.countable
      (f := fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have h0 : Measurable fun z : (ℝ × ℝ) × Key => z.1.1 + off :=
    (measurable_fst.comp measurable_fst).add_const _
  have hx : Measurable fun z : (ℝ × ℝ) × Key => z.2.2 := measurable_snd.comp measurable_snd
  have hc : ∀ t, Measurable fun z : (ℝ × ℝ) × Key => z.2.1 t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have e1 : {z : (ℝ × ℝ) × Key | (midCut e off B R z ∩ V).Nonempty} =
      {_z : (ℝ × ℝ) × Key | (halfᶜ ∩ V).Nonempty} ∪
        (⋃ t, {z : (ℝ × ℝ) × Key | ((z.2.1 t).trace ∩ V).Nonempty}) ∪
        ({z : (ℝ × ℝ) × Key | (dilation (Real.exp (e.sign * (z.1.1 + off))) '' R.trace ∩ V).Nonempty} ∪
          (fun z : (ℝ × ℝ) × Key => (z.1.1 + off, (vHeight B R.finish, vHeight B z.2.2.start))) ⁻¹'
            {q : ℝ × ℝ × ℝ | (vSeg B q.2.1 q.2.2 ∩
              dilation (Real.exp (e.sign * q.1)) ⁻¹' V).Nonempty} ∪
          {z : (ℝ × ℝ) × Key |
            (dilation (Real.exp (e.sign * (z.1.1 + off))) '' z.2.2.trace ∩ V).Nonempty}) := by
    ext z
    simp only [midCut, midBase, image_union, union_inter_distrib_right, iUnion_inter,
      union_nonempty, nonempty_iUnion, mem_union, mem_iUnion, mem_preimage, mem_ofPred_eq,
      image_inter_nonempty_iff]
  rw [e1]
  refine ((MeasurableSet.const _).union (MeasurableSet.iUnion fun t =>
    (measurableSet_trace_meets hV).preimage (hc t))).union
    (((measurableSet_dil_trace_meets e hV h0 measurable_const).union ?_).union
      (measurableSet_dil_trace_meets e hV h0 hx))
  have hv : Measurable fun z : (ℝ × ℝ) × Key =>
      (z.1.1 + off, (vHeight B R.finish, vHeight B z.2.2.start)) :=
    h0.prodMk (measurable_const.prodMk
      ((measurable_vHeight hB).comp (N1_1.measurable_start.comp hx)))
  refine MeasurableSet.preimage (IsOpen.measurableSet ?_) hv
  have e2 : {q : ℝ × ℝ × ℝ | (vSeg B q.2.1 q.2.2 ∩
        dilation (Real.exp (e.sign * q.1)) ⁻¹' V).Nonempty} =
      ⋃ u ∈ Icc (0 : ℝ) 1, {q : ℝ × ℝ × ℝ |
        dilation (Real.exp (e.sign * q.1)) (vPoint B q.2.1 q.2.2 u) ∈ V} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, vSeg]
    constructor
    · rintro ⟨p, ⟨u, hu, rfl⟩, hp⟩
      exact ⟨u, hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact ⟨_, ⟨u, hu, rfl⟩, hp⟩
  rw [e2]
  refine isOpen_biUnion fun u _ => hV.preimage ?_
  have hp : Continuous fun q : ℝ × ℝ × ℝ => vPoint B q.2.1 q.2.2 u :=
    (continuous_vPoint hB).comp (by fun_prop :
      Continuous fun q : ℝ × ℝ × ℝ => ((q.2.1, q.2.2), u))
  exact continuous_dilation_exp.comp
    ((continuous_const.mul continuous_fst).prodMk hp)

end Lib.N11_4F
end IGBlueprint
