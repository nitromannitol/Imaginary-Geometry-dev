import IGBlueprint.Walk
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic

/-! # 46.1, piece `disk_at`: the set of chords with a disk picture at a point is analytic

`ChartPicture z c L R`: the curves `L`, `R` from `pt z` bound, with a segment of the real line, a disk which
is the past of `c` at `pt z`. The set of `(z, c)` for which some `L`, `R` exist is the projection of a Borel
set of `(z, c, L, R, F, t)`, where `F` is a holomorphic injective map of the closed unit disk onto the past
and `t` the time of the visit of `pt z`. So it is null measurable for every finite measure. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

local instance : BorelSpace Sph := ⟨rfl⟩

open IGBlueprint

attribute [-instance] IGBlueprint.curveTopology

/-- The curves `L`, `R` from `pt z` bound, with a segment of the real line, a disk which is the past of
the chord `c` when `c` visits `pt z`. -/
def ChartPicture (z : ℂ) (c L R : Curve) : Prop :=
  ∃ A : Region,
    L.start = pt z ∧ R.start = pt z ∧
    L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
    L.Simple ∧ R.Simple ∧ L.trace ∩ R.trace = {pt z} ∧ Crosscut half (L.rev.join R) ∧
    JordanDisk A ∧ A ⊆ half ∧
    frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
    (c.through {pt z}).trace = closure A ∧ (∃! t, t ∈ c.times (pt z))

/-! ### Topology of the pieces -/

theorem isClosed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {s : Set (X × Y)} (hs : IsClosed s) : IsClosed {x | ∃ y, (x, y) ∈ s} := by
  have e : {x | ∃ y, (x, y) ∈ s} = Prod.fst '' s := by
    ext x; simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace s hs

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem isOpenEmbedding_pt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem pt_injective : Function.Injective pt := isOpenEmbedding_pt.injective

theorem isOpen_half : IsOpen half :=
  isOpenEmbedding_pt.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)

theorem measurable_value : Measurable value := by
  refine measurable_of_continuousOn_compl_singleton pole fun p hp => ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => exact (IGBlueprint.Lib.N1_1.continuousAt_value z).continuousWithinAt

theorem run_rep (c : Curve) (s : unitInterval) : c.run s = c.rep s :=
  by unfold Curve.run; rw [dif_pos s.2]

theorem trace_rep (c : Curve) : c.trace = range c.rep := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, (run_rep c ⟨s, hs⟩).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, s.2, run_rep c s⟩

theorem start_rep (c : Curve) : c.start = c.rep 0 := run_rep c 0

theorem finish_rep (c : Curve) : c.finish = c.rep 1 := run_rep c 1

theorem trace_linePiece (a b : ℝ) :
    (linePiece a b).trace = range fun u : unitInterval => realPt (a + (u : ℝ) * (b - a)) := by
  have hg : Continuous fun t : ℝ => realPt (a + t * (b - a)) :=
    continuous_pt.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have e : linePiece a b = Curve.ofRaw ⟨fun u : unitInterval => realPt (a + (u : ℝ) * (b - a)),
      hg.comp continuous_subtype_val⟩ := by
    show Curve.ofRaw _ = _
    congr 1
    ext u
    rw [IGBlueprint.Lib.N1_2.ofFun_spec hg.continuousOn u]
    rfl
  rw [e]
  exact IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw _

theorem measurableSet_ray (s : Side) : MeasurableSet s.physicalRay := by
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have hc : Continuous realPt := continuous_pt.comp Complex.continuous_ofReal
  have hr : MeasurableSet s.ray :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet
  exact hr.image_of_continuousOn_injOn hc.continuousOn
    (pt_injective.comp Complex.ofReal_injective).injOn

/-- Being a crosscut of the half plane is a Borel property of a curve. -/
theorem measurableSet_crosscut : MeasurableSet {c : Curve | Crosscut half c} := by
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have hrep := IGBlueprint.Lib.CurveRepMeasurable.measurable_rep
  have hev (s : unitInterval) : Measurable fun c : Curve => c.rep s :=
    (continuous_eval_const s).measurable.comp hrep
  have hopen : MeasurableSet {q : RawCurve | ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → q s ∈ half} := by
    have e : {q : RawCurve | ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → q s ∈ half}ᶜ =
        ⋃ n : ℕ, {q : RawCurve | ∃ s : unitInterval,
          (q, s) ∈ {p : RawCurve × unitInterval | (1 / (n + 1 : ℝ) ≤ (p.2 : ℝ) ∧
            (p.2 : ℝ) ≤ 1 - 1 / (n + 1 : ℝ)) ∧ p.1 p.2 ∈ halfᶜ}} := by
      ext q
      simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion, not_forall]
      constructor
      · rintro ⟨s, h0, h1, h⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.2 h1))
        have := lt_min_iff.1 hn
        exact ⟨n, s, ⟨this.1.le, by linarith [this.2]⟩, h⟩
      · rintro ⟨n, s, ⟨h0, h1⟩, h⟩
        have hn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        exact ⟨s, lt_of_lt_of_le hn h0, by linarith, h⟩
    refine MeasurableSet.of_compl ?_
    rw [e]
    refine MeasurableSet.iUnion fun n => (isClosed_exists ?_).measurableSet
    refine ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).inter ?_
    exact isOpen_half.isClosed_compl.preimage continuous_eval
  have e : {c : Curve | Crosscut half c} = {c : Curve | c.Simple} ∩
      (Curve.rep ⁻¹' {q : RawCurve | ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → q s ∈ half}) ∩
      (fun c : Curve => c.rep 0) ⁻¹' frontier half ∩ (fun c : Curve => c.rep 1) ⁻¹' frontier half := by
    ext c
    have h2 : c.openTrace ⊆ half ↔
        ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → c.rep s ∈ half := by
      constructor
      · intro h s h0 h1
        rw [← run_rep]
        exact h ⟨s, ⟨h0, h1⟩, rfl⟩
      · rintro h _ ⟨s, hs, rfl⟩
        have := run_rep c ⟨s, hs.1.le, hs.2.le⟩
        rw [show c.run s = c.rep ⟨s, hs.1.le, hs.2.le⟩ from this]
        exact h _ hs.1 hs.2
    simp only [Crosscut, mem_setOf_eq, mem_inter_iff, mem_preimage, start_rep, finish_rep, h2, and_assoc]
  rw [e]
  exact (((IGBlueprint.Lib.N4_5I.measurableSet_simple).inter (hrep hopen)).inter
    (hev 0 isClosed_frontier.measurableSet)).inter (hev 1 isClosed_frontier.measurableSet)

/-! ### The data of a picture -/

/-- Continuous maps of the closed unit disk. -/
abbrev DMap := C(closedBall (0 : ℂ) 1, ℂ)

local instance : MeasurableSpace DMap := borel DMap
local instance : BorelSpace DMap := ⟨rfl⟩

def ext (F : DMap) (w : ℂ) : ℂ := if h : w ∈ closedBall (0 : ℂ) 1 then F ⟨w, h⟩ else 0

theorem ext_of {F : DMap} {w : ℂ} (h : w ∈ closedBall (0 : ℂ) 1) : ext F w = F ⟨w, h⟩ := dif_pos h

theorem ext_val (F : DMap) (w : closedBall (0 : ℂ) 1) : ext F w = F w := ext_of w.2

/-- `F` is holomorphic and injective and maps the open disk into the half plane. -/
def HolInj (F : DMap) : Prop :=
  DifferentiableOn ℂ (ext F) (ball 0 1) ∧ Function.Injective F ∧ ∀ w ∈ ball (0 : ℂ) 1, 0 < (ext F w).im

def onEdge (w : sphere (0 : ℂ) 1) : closedBall (0 : ℂ) 1 := ⟨w, sphere_subset_closedBall w.2⟩

abbrev Parts := unitInterval ⊕ unitInterval ⊕ unitInterval

def parts (l r : RawCurve) (a b : ℝ) : Parts → Sph :=
  Sum.elim (fun u => realPt (a + (u : ℝ) * (b - a))) (Sum.elim l r)

/-- The image of the circle is the segment with the two curves. -/
def Bounds (F : DMap) (l r : RawCurve) (a b : ℝ) : Prop :=
  (∀ w, ∃ y, pt (F (onEdge w)) = parts l r a b y) ∧ ∀ y, ∃ w, pt (F (onEdge w)) = parts l r a b y

/-- The image of the closed disk is the curve `q` up to the time `t`. -/
def Fills (F : DMap) (q : RawCurve) (t : unitInterval) : Prop :=
  (∀ w : closedBall (0 : ℂ) 1, ∃ s : unitInterval, pt (F w) = q (IGBlueprint.Lib.N2_9.tmul t s)) ∧
    ∀ s : unitInterval, ∃ w : closedBall (0 : ℂ) 1, pt (F w) = q (IGBlueprint.Lib.N2_9.tmul t s)

def Visit (z : ℂ) (q : RawCurve) (t : unitInterval) : Prop := q t = pt z ∧ ∀ s, q s = pt z → s = t

def Meet (z : ℂ) (l r : RawCurve) : Prop :=
  (∃ s, l s = pt z) ∧ (∃ t, r t = pt z) ∧ ∀ s t, l s = r t → l s = pt z

abbrev Data := ℂ × Curve × Curve × Curve × DMap × unitInterval

def Good (x : Data) : Prop :=
  Visit x.1 x.2.1.rep x.2.2.2.2.2 ∧ x.2.2.1.rep 0 = pt x.1 ∧ x.2.2.2.1.rep 0 = pt x.1 ∧
    x.2.2.1.rep 1 ∈ Side.left.physicalRay ∧ x.2.2.2.1.rep 1 ∈ Side.right.physicalRay ∧
    x.2.2.1.Simple ∧ x.2.2.2.1.Simple ∧ Meet x.1 x.2.2.1.rep x.2.2.2.1.rep ∧
    Crosscut half (x.2.2.1.rev.join x.2.2.2.1) ∧ HolInj x.2.2.2.2.1 ∧
    Bounds x.2.2.2.2.1 x.2.2.1.rep x.2.2.2.1.rep (value (x.2.2.1.rep 1)).re (value (x.2.2.2.1.rep 1)).re ∧
    Fills x.2.2.2.2.1 x.2.1.rep x.2.2.2.2.2

/-! ### The data set is Borel -/

theorem isClosed_hol : IsClosed {F : DMap | DifferentiableOn ℂ (ext F) (ball 0 1)} := by
  refine IsSeqClosed.isClosed fun F G hF hG => ?_
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) (F := fun n => ext (F n))
    (TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_) (Eventually.of_forall hF) isOpen_ball
  have hu : TendstoUniformly (fun n => ⇑(F n)) G atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hG
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [Metric.tendstoUniformly_iff.1 hu e he] with n hn w hw
  rw [ext_of (ball_subset_closedBall hw), ext_of (ball_subset_closedBall hw)]
  exact hn _

theorem measurableSet_inj : MeasurableSet {F : DMap | Function.Injective F} := by
  have e : {F : DMap | Function.Injective F}ᶜ = ⋃ n : ℕ, {F : DMap |
      ∃ y : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, (F, y) ∈
        {p : DMap × (closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) |
          1 / (n + 1 : ℝ) ≤ dist p.2.1 p.2.2 ∧ p.1 p.2.1 = p.1 p.2.2}} := by
    ext F
    simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion, Function.Injective, not_forall]
    constructor
    · rintro ⟨a, b, h, hne⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact ⟨n, (a, b), hn.le, h⟩
    · rintro ⟨n, ⟨a, b⟩, hd, h⟩
      have hn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact ⟨a, b, h, dist_pos.1 (lt_of_lt_of_le hn hd)⟩
  refine MeasurableSet.of_compl ?_
  rw [e]
  refine MeasurableSet.iUnion fun n => (isClosed_exists ?_).measurableSet
  refine (isClosed_le continuous_const
    ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))).inter (isClosed_eq ?_ ?_)
  · exact continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · exact continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

theorem measurableSet_holInj : MeasurableSet {F : DMap | HolInj F} := by
  have him : MeasurableSet {F : DMap | ∀ w ∈ ball (0 : ℂ) 1, 0 < (ext F w).im} := by
    have e : {F : DMap | ∀ w ∈ ball (0 : ℂ) 1, 0 < (ext F w).im}ᶜ = ⋃ n : ℕ, {F : DMap |
        ∃ w : closedBall (0 : ℂ) 1, (F, w) ∈ {p : DMap × closedBall (0 : ℂ) 1 |
          ‖(p.2 : ℂ)‖ ≤ 1 - 1 / (n + 1 : ℝ) ∧ (p.1 p.2).im ≤ 0}} := by
      ext F
      simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion, not_forall, not_lt]
      constructor
      · rintro ⟨w, hw, h⟩
        have hw1 : ‖w‖ < 1 := by simpa using hw
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hw1)
        rw [ext_of (ball_subset_closedBall hw)] at h
        exact ⟨n, ⟨w, ball_subset_closedBall hw⟩, by change ‖w‖ ≤ _; linarith, h⟩
      · rintro ⟨n, w, hw, h⟩
        have hn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        have hb : (w : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]; linarith
        exact ⟨w, hb, by rwa [ext_val]⟩
    refine MeasurableSet.of_compl ?_
    rw [e]
    refine MeasurableSet.iUnion fun n => (isClosed_exists ?_).measurableSet
    refine (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).inter
      ?_
    exact isClosed_le (Complex.continuous_im.comp continuous_eval) continuous_const
  exact isClosed_hol.measurableSet.inter (measurableSet_inj.inter him)

theorem isClosed_bounds :
    IsClosed {p : DMap × RawCurve × RawCurve × ℝ × ℝ | Bounds p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have hF : Continuous fun q : (DMap × RawCurve × RawCurve × ℝ × ℝ) × (sphere (0 : ℂ) 1 × Parts) =>
      pt (q.1.1 (onEdge q.2.1)) := by
    refine continuous_pt.comp (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk ?_))
    exact Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) _
  have hP : Continuous fun q : (DMap × RawCurve × RawCurve × ℝ × ℝ) × Parts =>
      parts q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2 := by
    rw [continuous_iff_continuousAt]
    intro q
    have key : Continuous fun x : (DMap × RawCurve × RawCurve × ℝ × ℝ) × unitInterval =>
        realPt (x.1.2.2.2.1 + (x.2 : ℝ) * (x.1.2.2.2.2 - x.1.2.2.2.1)) :=
      continuous_pt.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have kl : Continuous fun x : (DMap × RawCurve × RawCurve × ℝ × ℝ) × unitInterval => x.1.2.1 x.2 :=
      continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    have kr : Continuous fun x : (DMap × RawCurve × RawCurve × ℝ × ℝ) × unitInterval => x.1.2.2.1 x.2 :=
      continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        continuous_fst))).prodMk continuous_snd)
    have hs : Continuous fun x : ((DMap × RawCurve × RawCurve × ℝ × ℝ) × unitInterval) ⊕
        (((DMap × RawCurve × RawCurve × ℝ × ℝ) × unitInterval) ⊕
          ((DMap × RawCurve × RawCurve × ℝ × ℝ) × unitInterval)) =>
        Sum.elim (fun x => realPt (x.1.2.2.2.1 + (x.2 : ℝ) * (x.1.2.2.2.2 - x.1.2.2.2.1)))
          (Sum.elim (fun x => x.1.2.1 x.2) (fun x => x.1.2.2.1 x.2)) x :=
      key.sumElim (kl.sumElim kr)
    let e := (Homeomorph.prodSumDistrib (X := DMap × RawCurve × RawCurve × ℝ × ℝ) (Y := unitInterval)
      (Z := unitInterval ⊕ unitInterval)).trans
      (Homeomorph.sumCongr (Homeomorph.refl _) Homeomorph.prodSumDistrib)
    have := hs.comp e.continuous
    refine (this.congr fun x => ?_).continuousAt
    obtain ⟨x, y⟩ := x
    rcases y with y | y | y <;> rfl
  have h1 : IsClosed {p : DMap × RawCurve × RawCurve × ℝ × ℝ | ∀ w : sphere (0 : ℂ) 1,
      ∃ y : Parts, pt (p.1 (onEdge w)) = parts p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 y} := by
    rw [ setOf_forall]
    refine isClosed_iInter fun w => isClosed_exists
      (s := {q : (DMap × RawCurve × RawCurve × ℝ × ℝ) × Parts |
        pt (q.1.1 (onEdge w)) = parts q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2}) (isClosed_eq ?_ hP)
    exact hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd) :
      Continuous fun q : (DMap × RawCurve × RawCurve × ℝ × ℝ) × Parts => (q.1, (w, q.2)))
  have h2 : IsClosed {p : DMap × RawCurve × RawCurve × ℝ × ℝ | ∀ y : Parts,
      ∃ w : sphere (0 : ℂ) 1, pt (p.1 (onEdge w)) = parts p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 y} := by
    rw [setOf_forall]
    refine isClosed_iInter fun y => isClosed_exists
      (s := {q : (DMap × RawCurve × RawCurve × ℝ × ℝ) × sphere (0 : ℂ) 1 |
        pt (q.1.1 (onEdge q.2)) = parts q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 y}) (isClosed_eq ?_ ?_)
    · exact hF.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const) :
        Continuous fun q : (DMap × RawCurve × RawCurve × ℝ × ℝ) × sphere (0 : ℂ) 1 => (q.1, (q.2, y)))
    · exact hP.comp (continuous_fst.prodMk continuous_const :
        Continuous fun q : (DMap × RawCurve × RawCurve × ℝ × ℝ) × sphere (0 : ℂ) 1 => (q.1, y))
  exact h1.inter h2

theorem isClosed_fills : IsClosed {p : DMap × RawCurve × unitInterval | Fills p.1 p.2.1 p.2.2} := by
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have ht : Continuous fun q : (DMap × RawCurve × unitInterval) × (closedBall (0 : ℂ) 1 × unitInterval) =>
      IGBlueprint.Lib.N2_9.tmul q.1.2.2 q.2.2 :=
    Continuous.subtype_mk (by fun_prop) _
  have hF : Continuous fun q : (DMap × RawCurve × unitInterval) × (closedBall (0 : ℂ) 1 × unitInterval) =>
      pt (q.1.1 q.2.1) :=
    continuous_pt.comp (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)))
  have hq : Continuous fun q : (DMap × RawCurve × unitInterval) × (closedBall (0 : ℂ) 1 × unitInterval) =>
      q.1.2.1 (IGBlueprint.Lib.N2_9.tmul q.1.2.2 q.2.2) :=
    continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk ht)
  have h := isClosed_eq hF hq
  have h1 : IsClosed {p : DMap × RawCurve × unitInterval | ∀ w : closedBall (0 : ℂ) 1,
      ∃ s : unitInterval, pt (p.1 w) = p.2.1 (IGBlueprint.Lib.N2_9.tmul p.2.2 s)} := by
    rw [setOf_forall]
    refine isClosed_iInter fun w => isClosed_exists (h.preimage
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd) :
        Continuous fun q : (DMap × RawCurve × unitInterval) × unitInterval => (q.1, (w, q.2))))
  have h2 : IsClosed {p : DMap × RawCurve × unitInterval | ∀ s : unitInterval,
      ∃ w : closedBall (0 : ℂ) 1, pt (p.1 w) = p.2.1 (IGBlueprint.Lib.N2_9.tmul p.2.2 s)} := by
    rw [setOf_forall]
    refine isClosed_iInter fun s => isClosed_exists (h.preimage
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const) :
        Continuous fun q : (DMap × RawCurve × unitInterval) × closedBall (0 : ℂ) 1 => (q.1, (q.2, s))))
  exact h1.inter h2

theorem measurableSet_visit :
    MeasurableSet {p : ℂ × RawCurve × unitInterval | Visit p.1 p.2.1 p.2.2} := by
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have h0 : IsClosed {p : ℂ × RawCurve × unitInterval | p.2.1 p.2.2 = pt p.1} :=
    isClosed_eq (continuous_eval.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))) (continuous_pt.comp continuous_fst)
  have h1 : MeasurableSet {p : ℂ × RawCurve × unitInterval | ∀ s, p.2.1 s = pt p.1 → s = p.2.2} := by
    have e : {p : ℂ × RawCurve × unitInterval | ∀ s, p.2.1 s = pt p.1 → s = p.2.2}ᶜ =
        ⋃ n : ℕ, {p : ℂ × RawCurve × unitInterval | ∃ s : unitInterval, (p, s) ∈
          {q : (ℂ × RawCurve × unitInterval) × unitInterval |
            q.1.2.1 q.2 = pt q.1.1 ∧ 1 / (n + 1 : ℝ) ≤ dist q.2 q.1.2.2}} := by
      ext p
      simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion, not_forall]
      constructor
      · rintro ⟨s, h, hne⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
        exact ⟨n, s, h, hn.le⟩
      · rintro ⟨n, s, h, hd⟩
        have hn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        exact ⟨s, h, dist_pos.1 (lt_of_lt_of_le hn hd)⟩
    refine MeasurableSet.of_compl ?_
    rw [e]
    refine MeasurableSet.iUnion fun n => (isClosed_exists ?_).measurableSet
    refine (isClosed_eq (continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp
      continuous_fst)).prodMk continuous_snd)) (continuous_pt.comp (continuous_fst.comp continuous_fst))).inter
      (isClosed_le (f := fun _ => (1 : ℝ) / (n + 1 : ℝ))
        (g := fun q : (ℂ × RawCurve × unitInterval) × unitInterval => dist q.2 q.1.2.2) continuous_const ?_)
    exact continuous_snd.dist (continuous_snd.comp (continuous_snd.comp continuous_fst))
  exact h0.measurableSet.inter h1

theorem measurableSet_meet :
    MeasurableSet {p : ℂ × RawCurve × RawCurve | Meet p.1 p.2.1 p.2.2} := by
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have hl : Continuous fun q : (ℂ × RawCurve × RawCurve) × unitInterval => q.1.2.1 q.2 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have hr : Continuous fun q : (ℂ × RawCurve × RawCurve) × unitInterval => q.1.2.2 q.2 :=
    continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have hz : Continuous fun q : (ℂ × RawCurve × RawCurve) × unitInterval => pt q.1.1 :=
    continuous_pt.comp (continuous_fst.comp continuous_fst)
  have h0 : IsClosed {p : ℂ × RawCurve × RawCurve | ∃ s, p.2.1 s = pt p.1} :=
    isClosed_exists (s := {q : (ℂ × RawCurve × RawCurve) × unitInterval | q.1.2.1 q.2 = pt q.1.1})
      (isClosed_eq hl hz)
  have h1 : IsClosed {p : ℂ × RawCurve × RawCurve | ∃ t, p.2.2 t = pt p.1} :=
    isClosed_exists (s := {q : (ℂ × RawCurve × RawCurve) × unitInterval | q.1.2.2 q.2 = pt q.1.1})
      (isClosed_eq hr hz)
  have h2 : MeasurableSet {p : ℂ × RawCurve × RawCurve | ∀ s t, p.2.1 s = p.2.2 t → p.2.1 s = pt p.1} := by
    have e : {p : ℂ × RawCurve × RawCurve | ∀ s t, p.2.1 s = p.2.2 t → p.2.1 s = pt p.1}ᶜ =
        ⋃ n : ℕ, {p : ℂ × RawCurve × RawCurve | ∃ y : unitInterval × unitInterval, (p, y) ∈
          {q : (ℂ × RawCurve × RawCurve) × (unitInterval × unitInterval) |
            q.1.2.1 q.2.1 = q.1.2.2 q.2.2 ∧
              q.1.2.1 q.2.1 ∈ (pt '' ball q.1.1 (1 / (n + 1 : ℝ)))ᶜ}} := by
      ext p
      simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion, not_forall]
      constructor
      · rintro ⟨s, t, h, hne⟩
        have : ∃ n : ℕ, p.2.1 s ∉ pt '' ball p.1 (1 / (n + 1 : ℝ)) := by
          by_contra hc
          push Not at hc
          obtain ⟨w, -, hw⟩ := hc 0
          have hw0 : w = p.1 := by
            refine dist_le_zero.1 (le_of_forall_pos_le_add fun e he => ?_)
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
            obtain ⟨v, hv, hv'⟩ := hc n
            have : v = w := pt_injective (hv'.trans hw.symm)
            rw [this, mem_ball] at hv
            linarith
          exact hne (by rw [← hw, hw0])
        obtain ⟨n, hn⟩ := this
        exact ⟨n, (s, t), h, hn⟩
      · rintro ⟨n, ⟨s, t⟩, h, hn⟩
        refine ⟨s, t, h, fun hz => hn ?_⟩
        exact ⟨p.1, mem_ball_self (by positivity), hz.symm⟩
    refine MeasurableSet.of_compl ?_
    rw [e]
    refine MeasurableSet.iUnion fun n => (isClosed_exists ?_).measurableSet
    have hl2 : Continuous fun q : (ℂ × RawCurve × RawCurve) × (unitInterval × unitInterval) =>
        q.1.2.1 q.2.1 :=
      continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd))
    have hr2 : Continuous fun q : (ℂ × RawCurve × RawCurve) × (unitInterval × unitInterval) =>
        q.1.2.2 q.2.2 :=
      continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd))
    refine (isClosed_eq hl2 hr2).inter ?_
    have ho : IsOpen {q : (ℂ × RawCurve × RawCurve) × (unitInterval × unitInterval) |
        q.1.2.1 q.2.1 ∈ pt '' ball q.1.1 (1 / (n + 1 : ℝ))} := by
      have hU : IsOpen {v : ℂ × ℂ | dist v.2 v.1 < 1 / (n + 1 : ℝ)} :=
        isOpen_lt (continuous_snd.dist continuous_fst) continuous_const
      have hm : IsOpenMap (Prod.map id pt : ℂ × ℂ → ℂ × Sph) :=
        IsOpenMap.id.prodMap isOpenEmbedding_pt.isOpenMap
      have := (hm _ hU).preimage
        ((continuous_fst.comp continuous_fst).prodMk hl2 :
          Continuous fun q : (ℂ × RawCurve × RawCurve) × (unitInterval × unitInterval) =>
            (q.1.1, q.1.2.1 q.2.1))
      convert this using 1
      ext q
      simp only [mem_setOf_eq, mem_preimage, mem_image, mem_ball, Prod.map_apply, id_eq, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro ⟨w, hw, e⟩
        exact ⟨q.1.1, w, hw, rfl, e⟩
      · rintro ⟨a, w, hw, rfl, e⟩
        exact ⟨w, hw, e⟩
    exact ho.isClosed_compl
  exact h0.measurableSet.inter (h1.measurableSet.inter h2)

theorem measurableSet_good : MeasurableSet {x : Data | Good x} := by
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have hrep := IGBlueprint.Lib.CurveRepMeasurable.measurable_rep
  have hz : Measurable fun x : Data => x.1 := measurable_fst
  have hc : Measurable fun x : Data => x.2.1 := measurable_fst.comp measurable_snd
  have hL : Measurable fun x : Data => x.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hR : Measurable fun x : Data => x.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hF : Measurable fun x : Data => x.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have ht : Measurable fun x : Data => x.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hl : Measurable fun x : Data => x.2.2.1.rep := hrep.comp hL
  have hr : Measurable fun x : Data => x.2.2.2.1.rep := hrep.comp hR
  have hq : Measurable fun x : Data => x.2.1.rep := hrep.comp hc
  have ev (s : unitInterval) {g : Data → RawCurve} (hg : Measurable g) : Measurable fun x => g x s :=
    (continuous_eval_const s).measurable.comp hg
  have hpt : Measurable fun x : Data => pt x.1 := continuous_pt.measurable.comp hz
  have eqm {f g : Data → Sph} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
    (hf.prodMk hg) isClosed_diagonal.measurableSet
  have m1 : MeasurableSet {x : Data | Visit x.1 x.2.1.rep x.2.2.2.2.2} :=
    (hz.prodMk (hq.prodMk ht)) measurableSet_visit
  have m2 := eqm (ev 0 hl) hpt
  have m3 := eqm (ev 0 hr) hpt
  have m4 : MeasurableSet {x : Data | x.2.2.1.rep 1 ∈ Side.left.physicalRay} :=
    (ev 1 hl) (measurableSet_ray _)
  have m5 : MeasurableSet {x : Data | x.2.2.2.1.rep 1 ∈ Side.right.physicalRay} :=
    (ev 1 hr) (measurableSet_ray _)
  have m6 : MeasurableSet {x : Data | x.2.2.1.Simple} := hL IGBlueprint.Lib.N4_5I.measurableSet_simple
  have m7 : MeasurableSet {x : Data | x.2.2.2.1.Simple} := hR IGBlueprint.Lib.N4_5I.measurableSet_simple
  have m8 : MeasurableSet {x : Data | Meet x.1 x.2.2.1.rep x.2.2.2.1.rep} :=
    (hz.prodMk (hl.prodMk hr)) measurableSet_meet
  have hj : Measurable fun x : Data => x.2.2.1.rev.join x.2.2.2.1 :=
    IGBlueprint.Lib.CurveMeas.measurable_join.comp
      ((IGBlueprint.Lib.N17_2Rev.continuous_rev.measurable.comp hL).prodMk hR)
  have m9 : MeasurableSet {x : Data | Crosscut half (x.2.2.1.rev.join x.2.2.2.1)} :=
    hj measurableSet_crosscut
  have m10 : MeasurableSet {x : Data | HolInj x.2.2.2.2.1} := hF measurableSet_holInj
  have hv (g : Data → RawCurve) (hg : Measurable g) : Measurable fun x => (value (g x 1)).re :=
    Complex.measurable_re.comp (measurable_value.comp (ev 1 hg))
  have m11 : MeasurableSet {x : Data | Bounds x.2.2.2.2.1 x.2.2.1.rep x.2.2.2.1.rep
      (value (x.2.2.1.rep 1)).re (value (x.2.2.2.1.rep 1)).re} :=
    (hF.prodMk (hl.prodMk (hr.prodMk ((hv _ hl).prodMk (hv _ hr))))) isClosed_bounds.measurableSet
  have m12 : MeasurableSet {x : Data | Fills x.2.2.2.2.1 x.2.1.rep x.2.2.2.2.2} :=
    (hF.prodMk (hq.prodMk ht)) isClosed_fills.measurableSet
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter (m8.inter
    (m9.inter (m10.inter (m11.inter m12))))))))))

/-! ### The data set and the pictures -/

theorem range_tmul (c : Curve) (t : unitInterval) :
    (range fun s : unitInterval => c.rep (IGBlueprint.Lib.N2_9.tmul t s)) = c.run '' Icc 0 (t : ℝ) := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(t : ℝ) * s, ⟨mul_nonneg t.2.1 s.2.1, mul_le_of_le_one_right t.2.1 s.2.2⟩, ?_⟩
    exact run_rep c (IGBlueprint.Lib.N2_9.tmul t s)
  · rintro ⟨r, hr, rfl⟩
    have hrI : r ∈ unitInterval := ⟨hr.1, hr.2.trans t.2.2⟩
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · have : r = 0 := le_antisymm (h0 ▸ hr.2) hr.1
      refine ⟨0, ?_⟩
      show c.rep (IGBlueprint.Lib.N2_9.tmul t 0) = c.run r
      rw [run_rep c ⟨r, hrI⟩]
      congr 1
      apply Subtype.ext
      simp [IGBlueprint.Lib.N2_9.tmul, this]
    · have hs : r / t ∈ unitInterval := ⟨div_nonneg hr.1 h0.le, (div_le_one h0).2 hr.2⟩
      refine ⟨⟨r / t, hs⟩, ?_⟩
      show c.rep (IGBlueprint.Lib.N2_9.tmul t ⟨r / t, hs⟩) = c.run r
      rw [run_rep c ⟨r, hrI⟩]
      congr 1
      apply Subtype.ext
      simp [IGBlueprint.Lib.N2_9.tmul, mul_div_cancel₀ r h0.ne']

theorem firstTime_visit {z : ℂ} {c : Curve} {t : unitInterval} (ht : c.run t = pt z)
    (hu : ∀ s ∈ unitInterval, c.run s = pt z → s = (t : ℝ)) : c.firstTime {pt z} = t := by
  have e : insert 1 {s ∈ unitInterval | c.run s ∈ ({pt z} : Set Sph)} = {1, (t : ℝ)} := by
    congr 1
    ext s
    constructor
    · rintro ⟨hs, h⟩; exact hu s hs h
    · rintro rfl; exact ⟨t.2, ht⟩
  rw [Curve.firstTime, e, csInf_pair, inf_eq_right.2 t.2.2]

theorem through_visit {z : ℂ} {c : Curve} {t : unitInterval} (ht : c.run t = pt z)
    (hu : ∀ s ∈ unitInterval, c.run s = pt z → s = (t : ℝ)) :
    (c.through {pt z}).trace = range fun s : unitInterval => c.rep (IGBlueprint.Lib.N2_9.tmul t s) := by
  rw [IGBlueprint.Lib.N6_3Fin.trace_through, firstTime_visit ht hu, range_tmul]

theorem pole_notMem_pt (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

/-- The point at infinity is not on the boundary of a picture. -/
theorem pole_notMem_closure {A : Region} {L R : Curve} {z a b : ℂ} (hA : IsOpen A) (hAh : A ⊆ half)
    (hLs : L.start = pt z) (hRs : R.start = pt z) (hLf : L.finish = pt a) (hRf : R.finish = pt b)
    (hc : Crosscut half (L.rev.join R)) {x y : ℝ}
    (hfr : frontier A = (linePiece x y).trace ∪ L.trace ∪ R.trace) : pole ∉ closure A := by
  have hph : pole ∉ half := by
    rintro ⟨w, -, hw⟩
    exact pole_notMem_pt w hw
  have hj : L.rev.finish = R.start := by
    rw [IGBlueprint.Lib.N31_6.finish_rev, hLs, hRs]
  have hJ : pole ∉ (L.rev.join R).trace := by
    rintro ⟨s, hs, e⟩
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · have : (L.rev.join R).start = pole := by rw [Curve.start, h0]; exact e
      rw [IGBlueprint.Lib.N31_6.start_join hj, IGBlueprint.Lib.N31_6.start_rev, hLf] at this
      exact pole_notMem_pt _ this
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · have : (L.rev.join R).finish = pole := by rw [Curve.finish, ← h1]; exact e
      rw [IGBlueprint.Lib.N31_6.finish_join hj, hRf] at this
      exact pole_notMem_pt _ this
    exact hph (hc.2.1 ⟨s, ⟨h0, h1⟩, e⟩)
  rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj, IGBlueprint.Lib.N10_7Fin.rev_trace] at hJ
  intro hcl
  rcases (closure_eq_self_union_frontier A ▸ hcl) with h | h
  · exact hph (hAh h)
  rw [hfr] at h
  rcases h with (h | h) | h
  · rw [trace_linePiece] at h
    obtain ⟨u, hu⟩ := h
    exact pole_notMem_pt _ hu
  · exact hJ (Or.inl h)
  · exact hJ (Or.inr h)

theorem sphere_eq_diff : sphere (0 : ℂ) 1 = closedBall 0 1 \ ball 0 1 := (closedBall_diff_ball ..).symm

theorem disc_eq : disc = pt '' ball (0 : ℂ) 1 := rfl

theorem closure_disc_eq : closure disc = pt '' closedBall (0 : ℂ) 1 := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image continuous_pt).isClosed
  · rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image continuous_pt

theorem chartPicture_of_good {x : Data} (h : Good x) :
    ChartPicture x.1 x.2.1 x.2.2.1 x.2.2.2.1 := by
  obtain ⟨z, c, L, R, F, t⟩ := x
  obtain ⟨hv, hLs, hRs, hLf, hRf, hLsim, hRsim, hm, hcr, hF, hb, hf⟩ := h
  change Visit z c.rep t at hv
  change L.rep 0 = pt z at hLs
  change R.rep 0 = pt z at hRs
  change L.rep 1 ∈ Side.left.physicalRay at hLf
  change R.rep 1 ∈ Side.right.physicalRay at hRf
  change Meet z L.rep R.rep at hm
  change Crosscut half (L.rev.join R) at hcr
  change HolInj F at hF
  change Bounds F L.rep R.rep (value (L.rep 1)).re (value (R.rep 1)).re at hb
  change Fills F c.rep t at hf
  change L.Simple at hLsim
  change R.Simple at hRsim
  change ChartPicture z c L R
  rw [← start_rep] at hLs hRs
  simp only [← finish_rep] at hLf hRf hb
  set G : Sph → Sph := fun p => pt (ext F (value p)) with hG
  set A : Region := pt '' (ext F '' ball 0 1) with hA
  have hGpt : ∀ w, G (pt w) = pt (ext F w) := fun w => rfl
  have hinjball : InjOn (ext F) (closedBall 0 1) := by
    intro a ha b hb' e
    rw [ext_of ha, ext_of hb'] at e
    exact Subtype.ext_iff.1 (hF.2.1 e)
  have hcont : ContinuousOn (ext F) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    refine F.continuous.congr fun w => ?_
    exact (ext_val F w).symm
  have hopen : IsOpen (ext F '' ball 0 1) := by
    rcases (hF.1.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with
      ⟨w, hw⟩ | ho
    · exfalso
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; norm_num
      have := hinjball (ball_subset_closedBall h0) (ball_subset_closedBall h1)
        ((hw _ h0).trans (hw _ h1).symm)
      norm_num at this
    · exact ho _ subset_rfl isOpen_ball
  have hAopen : IsOpen A := isOpenEmbedding_pt.isOpenMap _ hopen
  have hAreg : IsRegion A := by
    refine ⟨hAopen, IsConnected.image ?_ _ continuous_pt.continuousOn⟩
    exact (isConnected_ball one_pos).image _ (hcont.mono ball_subset_closedBall)
  have hAG : G '' disc = A := by
    rw [disc_eq, hA, image_image, image_image]
    exact image_congr fun w _ => hGpt w
  have hcl : G '' closure disc = pt '' (ext F '' closedBall 0 1) := by
    rw [closure_disc_eq, image_image, image_image]
    exact image_congr fun w _ => hGpt w
  have hGc : ContinuousOn G (closure disc) := by
    rw [closure_disc_eq, isOpenEmbedding_pt.continuousOn_image_iff]
    exact continuous_pt.comp_continuousOn hcont
  have hGinj : InjOn G (closure disc) := by
    rw [closure_disc_eq]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩ e
    rw [hGpt, hGpt] at e
    exact congrArg pt (hinjball ha hb' (pt_injective e))
  have hAcl : closure A = G '' closure disc := by
    apply Subset.antisymm
    · refine closure_minimal ?_ ?_
      · rw [← hAG]
        exact image_mono subset_closure
      · rw [hcl]
        exact (((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont).image continuous_pt).isClosed
    · rw [← hAG]
      exact hGc.image_closure
  have hfr : frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace := by
    have e1 : frontier A = pt '' (ext F '' sphere 0 1) := by
      rw [hAopen.frontier_eq, hAcl, hcl, sphere_eq_diff]
      rw [hA, (hinjball.image_diff_subset ball_subset_closedBall), image_diff pt_injective]
    rw [e1, trace_linePiece, trace_rep L, trace_rep R, union_assoc]
    have e2 : pt '' (ext F '' sphere 0 1) =
        range (parts L.rep R.rep (value L.finish).re (value R.finish).re) := by
      apply Subset.antisymm
      · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        obtain ⟨y, hy⟩ := hb.1 ⟨w, hw⟩
        refine ⟨y, hy.symm.trans ?_⟩
        rw [ext_of (sphere_subset_closedBall hw)]
        rfl
      · rintro _ ⟨y, rfl⟩
        obtain ⟨w, hw⟩ := hb.2 y
        refine ⟨_, ⟨w, w.2, rfl⟩, ?_⟩
        rw [← hw, ext_of (sphere_subset_closedBall w.2)]
        rfl
    rw [e2, parts, Set.Sum.elim_range, Set.Sum.elim_range]
  have hAh : A ⊆ half := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, hF.2.2 w hw, rfl⟩
  have hrun : c.run t = pt z := (run_rep c t).trans hv.1
  have huniq : ∀ s ∈ unitInterval, c.run s = pt z → s = (t : ℝ) := by
    intro s hs e
    exact congrArg Subtype.val (hv.2 ⟨s, hs⟩ ((run_rep c ⟨s, hs⟩).symm.trans e))
  have htr : (c.through {pt z}).trace = closure A := by
    rw [through_visit hrun huniq, hAcl, hcl]
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      obtain ⟨w, hw⟩ := hf.2 s
      refine ⟨_, ⟨w, w.2, rfl⟩, ?_⟩
      show pt (ext F w) = c.rep (IGBlueprint.Lib.N2_9.tmul t s)
      rw [ext_val]; exact hw
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := hf.1 ⟨w, hw⟩
      refine ⟨s, ?_⟩
      show c.rep (IGBlueprint.Lib.N2_9.tmul t s) = pt (ext F w)
      rw [ext_of hw]; exact hs.symm
  have hmeet : L.trace ∩ R.trace = {pt z} := by
    rw [trace_rep L, trace_rep R]
    apply Subset.antisymm
    · rintro y ⟨⟨s, rfl⟩, ⟨u, e⟩⟩
      exact hm.2.2 s u e.symm
    · rintro y rfl
      exact ⟨hm.1, hm.2.1⟩
  refine ⟨A, hLs, hRs, hLf, hRf, hLsim, hRsim, hmeet, hcr,
    ⟨G, ⟨⟨?_, hAreg, ?_, hGc.mono subset_closure, ?_⟩, hGc⟩, hGinj⟩, hAh, hfr, htr,
    t, ⟨t.2, hrun⟩, ?_⟩
  · exact ⟨isOpenEmbedding_pt.isOpenMap _ isOpen_ball,
      (isConnected_ball one_pos).image _ continuous_pt.continuousOn⟩
  · refine ⟨?_, hGinj.mono subset_closure, hAG.ge⟩
    intro y hy
    rw [← hAG]
    exact mem_image_of_mem _ hy
  · rintro w hw -
    have hwb : w ∈ ball (0 : ℂ) 1 := by
      obtain ⟨v, hv', e⟩ := hw
      rwa [← pt_injective e]
    exact hF.1.differentiableAt (isOpen_ball.mem_nhds hwb)
  · rintro s ⟨hs, e⟩
    exact huniq s hs e

theorem good_of_chartPicture {z : ℂ} {c L R : Curve} (h : ChartPicture z c L R) :
    ∃ (F : DMap) (t : unitInterval), Good (z, c, L, R, F, t) := by
  obtain ⟨A, hLs, hRs, hLf, hRf, hLsim, hRsim, hmeet, hcr, ⟨f, ⟨⟨-, hAreg, hbij, -, hdiff⟩, hfc⟩, hfi⟩,
    hAh, hfr, htr, t0, ht0, huniq⟩ := h
  set t : unitInterval := ⟨t0, ht0.1⟩ with ht
  have hrun : c.run t = pt z := ht0.2
  have hu : ∀ s ∈ unitInterval, c.run s = pt z → s = (t : ℝ) := fun s hs e => huniq s ⟨hs, e⟩
  obtain ⟨a, haray, ha⟩ := hLf
  obtain ⟨b, hbray, hb⟩ := hRf
  have hpole : pole ∉ closure A :=
    pole_notMem_closure hAreg.1 hAh hLs hRs (a := a) (b := b) ha.symm hb.symm hcr hfr
  have hclim : f '' closure disc = closure A := by
    apply Subset.antisymm
    · exact hfc.image_closure.trans (closure_mono (image_subset_iff.2 hbij.mapsTo))
    · refine closure_minimal (hbij.surjOn.trans (image_mono subset_closure)) ?_
      have hk : IsCompact (closure disc) := by
        rw [closure_disc_eq]
        exact (isCompact_closedBall (0 : ℂ) 1).image continuous_pt
      exact (hk.image_of_continuousOn hfc).isClosed
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := fun w hw => by
    rw [closure_disc_eq]; exact ⟨w, hw, rfl⟩
  have hfin : ∀ w ∈ closedBall (0 : ℂ) 1, pt (value (f (pt w))) = f (pt w) := by
    intro w hw
    have h1 : f (pt w) ∈ closure A := hclim ▸ mem_image_of_mem f (hmem w hw)
    have h2 : f (pt w) ≠ pole := fun e => hpole (e ▸ h1)
    revert h2
    generalize f (pt w) = p
    intro h2
    induction p using OnePoint.rec with
    | infty => exact absurd rfl h2
    | coe v => rfl
  have hFc : Continuous fun w : closedBall (0 : ℂ) 1 => value (f (pt w)) := by
    rw [continuous_iff_continuousAt]
    intro w
    have h1 : Continuous fun w : closedBall (0 : ℂ) 1 => f (pt w) :=
      hfc.comp_continuous (continuous_pt.comp continuous_subtype_val) fun w => hmem _ w.2
    have h2 : ContinuousAt value (f (pt w)) := by
      rw [← hfin w w.2]
      exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact ContinuousAt.comp (f := fun w : closedBall (0 : ℂ) 1 => f (pt w)) h2 h1.continuousAt
  set F : DMap := ⟨_, hFc⟩ with hF
  have hFw : ∀ w (hw : w ∈ closedBall (0 : ℂ) 1), ext F w = value (f (pt w)) := fun w hw => by
    rw [ext_of hw]; rfl
  have hptF : ∀ w : closedBall (0 : ℂ) 1, pt (F w) = f (pt w) := fun w => hfin w w.2
  have hdisc : ∀ w ∈ ball (0 : ℂ) 1, pt w ∈ disc := fun w hw => ⟨w, hw, rfl⟩
  have hF1 : DifferentiableOn ℂ (ext F) (ball 0 1) := by
    intro w hw
    have h2 : f (pt w) ≠ pole := by
      rw [← hfin w (ball_subset_closedBall hw)]
      exact pole_notMem_pt _
    have h3 := hdiff w (hdisc w hw) h2
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    exact hFw v (ball_subset_closedBall hv)
  have hF2 : Function.Injective F := by
    intro v w e
    have := hfi (hmem v v.2) (hmem w w.2) (by rw [← hptF, ← hptF, e])
    exact Subtype.ext (pt_injective this)
  have hF3 : ∀ w ∈ ball (0 : ℂ) 1, 0 < (ext F w).im := by
    intro w hw
    have h1 := hAh (hbij.mapsTo (hdisc w hw))
    rw [← hfin w (ball_subset_closedBall hw)] at h1
    obtain ⟨v, hv, e⟩ := h1
    rw [hFw w (ball_subset_closedBall hw), ← pt_injective e]
    exact hv
  have hfrS : frontier A = f '' (pt '' sphere (0 : ℂ) 1) := by
    rw [hAreg.1.frontier_eq, ← hclim, ← hbij.image_eq, ← hfi.image_diff_subset subset_closure,
      closure_disc_eq, disc_eq, ← image_diff pt_injective, sphere_eq_diff]
  have hbounds : f '' (pt '' sphere (0 : ℂ) 1) =
      range (parts L.rep R.rep (value L.finish).re (value R.finish).re) := by
    rw [← hfrS, hfr, trace_linePiece, trace_rep L, trace_rep R, union_assoc, parts,
      Set.Sum.elim_range, Set.Sum.elim_range]
  have hthr : (range fun s : unitInterval => c.rep (IGBlueprint.Lib.N2_9.tmul t s)) =
      f '' closure disc := by
    rw [← through_visit hrun hu, htr, hclim]
  refine ⟨F, t, ⟨(run_rep c t).symm.trans hrun, fun s e => ?_⟩, (start_rep L).symm.trans hLs,
    (start_rep R).symm.trans hRs, ?_, ?_, hLsim, hRsim, ?_, hcr, ⟨hF1, hF2, hF3⟩, ?_, ?_⟩
  · exact Subtype.ext (hu s s.2 ((run_rep c s).trans e))
  · show L.rep 1 ∈ Side.left.physicalRay
    rw [← finish_rep, ← ha]
    exact ⟨a, haray, rfl⟩
  · show R.rep 1 ∈ Side.right.physicalRay
    rw [← finish_rep, ← hb]
    exact ⟨b, hbray, rfl⟩
  · show Meet z L.rep R.rep
    have h1 : pt z ∈ L.trace ∩ R.trace := by rw [hmeet]; exact rfl
    rw [trace_rep L, trace_rep R] at h1
    refine ⟨h1.1, h1.2, fun s u e => ?_⟩
    have h2 : L.rep s ∈ L.trace ∩ R.trace := by
      rw [trace_rep L, trace_rep R]
      exact ⟨⟨s, rfl⟩, ⟨u, e.symm⟩⟩
    rw [hmeet] at h2
    exact h2
  · show Bounds F L.rep R.rep (value (L.rep 1)).re (value (R.rep 1)).re
    rw [← finish_rep, ← finish_rep]
    constructor
    · intro w
      have h1 : pt (F (onEdge w)) ∈ f '' (pt '' sphere (0 : ℂ) 1) :=
        ⟨_, ⟨w, w.2, rfl⟩, (hptF (onEdge w)).symm⟩
      rw [hbounds] at h1
      obtain ⟨y, hy⟩ := h1
      exact ⟨y, hy.symm⟩
    · intro y
      have h1 : parts L.rep R.rep (value L.finish).re (value R.finish).re y ∈
          f '' (pt '' sphere (0 : ℂ) 1) := by
        rw [hbounds]; exact mem_range_self y
      obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h1
      exact ⟨⟨w, hw⟩, (hptF (onEdge ⟨w, hw⟩)).trans e⟩
  · show Fills F c.rep t
    constructor
    · intro w
      have h1 : pt (F w) ∈ f '' closure disc := ⟨_, hmem w w.2, (hptF w).symm⟩
      rw [← hthr] at h1
      obtain ⟨s, hs⟩ := h1
      exact ⟨s, hs.symm⟩
    · intro s
      have h1 : c.rep (IGBlueprint.Lib.N2_9.tmul t s) ∈ f '' closure disc := by
        rw [← hthr]; exact mem_range_self s
      rw [closure_disc_eq] at h1
      obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h1
      exact ⟨⟨w, hw⟩, (hptF ⟨w, hw⟩).trans e⟩

/-- **The pairs `(z, c)` with a disk picture form an analytic set.** -/
theorem analyticSet_picture : AnalyticSet {p : ℂ × Curve | ∃ L R, ChartPicture p.1 p.2 L R} := by
  have e : {p : ℂ × Curve | ∃ L R, ChartPicture p.1 p.2 L R} =
      (fun x : Data => (x.1, x.2.1)) '' {x : Data | Good x} := by
    ext ⟨z, c⟩
    constructor
    · rintro ⟨L, R, h⟩
      obtain ⟨F, t, hg⟩ := good_of_chartPicture h
      exact ⟨_, hg, rfl⟩
    · rintro ⟨x, hx, e⟩
      rw [← e]
      exact ⟨_, _, chartPicture_of_good hx⟩
  rw [e]
  haveI := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  exact measurableSet_good.analyticSet_image
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

end IGBlueprint.Lib.N46_1
