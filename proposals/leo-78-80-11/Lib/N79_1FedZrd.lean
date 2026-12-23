import IGBlueprint.Lib.N79_1FedTop

/-!
# `follows_edge` of node 79.1: the readers of the edge lines at a real height

The same as `N79_1FedRdr` for a real height (the height of the start). `Zev`: the event of `ZeroStep`; `Zev_null`: it is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (halfBall rot halfD)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {r₁ : ℝ} {c ε : ℚ} {x : ℝ}

/-- The data of an edge line with real height. -/
structure OkR (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (c ε : ℚ) (x : ℝ) : Prop where
  pos : 0 < ε
  small : 2 * (ε : ℝ) < min π I.modulus
  lt : (ε : ℝ) < r₁
  near : |x - c| < ε
  ready : ((I.edgeSteps p c ε).word p.q (-x) 0).ready

/-- The function of `edgeLine`, constant where its value leaves the half disc. -/
def rdR (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (x : ℝ) (g : Fld (halfDisc c ε)) : Curve :=
  if (Classical.epsilon (I.EdgeVersion p false c ε x) g).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε then
    Classical.epsilon (I.EdgeVersion p false c ε x) g else Curve.const (pt 0)

theorem versionR_spec (hp : p.good) (h : OkR p I r₁ c ε x) :
    I.EdgeVersion p false c ε x (Classical.epsilon (I.EdgeVersion p false c ε x)) :=
  Classical.epsilon_spec (HalfDiscLine.exists_stopped_line_reader hp.1 (N79_1PosSta.edgeSteps_spec p I c ε).1 (-x) (pathAngle p false)
    c ε h.ready (by rw [show -x + c = -(x - c) by ring, abs_neg]; exact h.near))

theorem rdR_reads (hp : p.good) (h : OkR p I r₁ c ε x) : Reads p.q (I.edgeSteps p c ε) c ε x (rdR p I c ε x) := by
  obtain ⟨hm, he⟩ := versionR_spec hp h
  obtain ⟨hv, -⟩ := N79_1PosSta.edgeSteps_spec p I c ε
  refine ⟨Measurable.ite (hm (IGBlueprint.Lib.N79_1Graphs.measurableSet_trace_subset (closed_ball c ε))) hm measurable_const, ?_⟩
  have hlaw := N79Transfer.field_law hp.1.1 hv (-x) (pathAngle p false) h.ready
  have h2 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ N79_1PosSta.ae_graph hp.1 h.ready)
  filter_upwards [he, h2] with g e1 e3
  have hin : (Classical.epsilon (I.EdgeVersion p false c ε x) (restrictField (halfDisc c ε) g)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
    rw [e1]
    refine through_in (closed_ball c ε) ?_ ?_
    · rw [compl_compl]
      refine image_mono fun ζ hζ => ?_
      rw [mem_closedBall_iff_norm, sub_neg_eq_add]; exact hζ.2.le
    · have e4 : (I.edgeSteps p c ε).line p.q (-x) (pathAngle p false) g = (graphPath p.q ((I.edgeSteps p c ε).word p.q (-x) (pathAngle p false))
          (N79Transfer.shift p.q (-x) (pathAngle p false) g)).map (translate ((-x : ℝ) : ℂ)) := by rw [hlaw.2 g]
      have h0 : ((I.edgeSteps p c ε).line p.q (-x) (pathAngle p false) g).run 0 = pt ((-x : ℝ) : ℂ) := by
        have := N6_3Fin.map_start_of (N30_2Trace.continuous_translate ((-x : ℝ) : ℂ)) (graphPath p.q ((I.edgeSteps p c ε).word p.q (-x) (pathAngle p false))
          (N79Transfer.shift p.q (-x) (pathAngle p false) g))
        rw [e4]
        show Curve.start _ = _
        rw [this]
        refine (congrArg (translate ((-x : ℝ) : ℂ)) e3.2.1).trans ?_
        show pt (0 + ((-x : ℝ) : ℂ)) = _; rw [zero_add]
      rw [h0]
      refine mem_image_of_mem _ ?_
      rw [mem_closedBall_iff_norm, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        show -x + c = -(x - c) by ring, abs_neg]
      exact h.near.le
  show rdR p I c ε x _ = _
  unfold rdR
  rw [ite_eq_left hin]; exact e1

/-- Where the reader is not constant, the edge line is its turned image. -/
theorem edgeLine_rdR {h : Fld I.window} (hin : (Classical.epsilon (I.EdgeVersion p false c ε x) (I.edgeField p h c ε)).trace ⊆
    pt '' closedBall (-((c : ℝ) : ℂ)) ε) : I.edgeLine p false c ε x h = (rdR p I c ε x (I.edgeField p h c ε)).map rot := by
  unfold rdR
  rw [ite_eq_left hin]
  exact N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (hin ⟨t, ht, rfl⟩)

/-- The edge line of the disk field. -/
theorem lineR_meas (hp : p.good) (hI : I.marked) (ht : TipRead I) (h : OkR p I r₁ c ε x) :
    Measurable fun φ : DiskField => (rdR p I c ε x (readHalf p I c ε φ)).map rot :=
  (N79_1PosSta.meas_map N79_1Edge.continuous_rot).comp ((rdR_reads hp h).1.comp (readHalf_meas hI ht h.small))

/-- **The event of the start.** -/
def Zev (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (G : Radial → Curve) (x : ℝ) : Set DiskPair :=
  {y | ∃ c ε b : ℚ, OkR p I r₁ c ε x ∧ 0 < b ∧ (b : ℝ) < 1 ∧ ((G y.1).part 0 b).subarc ((rdR p I c ε x (readHalf p I c ε y.2)).map rot)}

theorem Zev_null (hp : p.good) (hI : I.marked) (ht : TipRead I) {G : Radial → Curve} (hG : Measurable G) (μ : Measure DiskPair)
    [IsFiniteMeasure μ] : NullMeasurableSet (Zev p I r₁ G x) μ := by
  have e : Zev p I r₁ G x = ⋃ c : ℚ, ⋃ ε : ℚ, ⋃ b : ℚ, {y | OkR p I r₁ c ε x ∧ 0 < b ∧ (b : ℝ) < 1 ∧
      ((G y.1).part 0 b).subarc ((rdR p I c ε x (readHalf p I c ε y.2)).map rot)} := by
    ext y; simp only [Zev, mem_iUnion]; rfl
  rw [e]
  refine .iUnion fun c => .iUnion fun ε => .iUnion fun b => ?_
  by_cases h : OkR p I r₁ c ε x ∧ 0 < b ∧ (b : ℝ) < 1
  swap
  · refine nullMeasurableSet_empty.congr ?_
    exact Eventually.of_forall fun y => propext ⟨fun h' => absurd h' (notMem_empty _), fun h' => absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ h⟩
  set f : DiskPair → Curve × Curve := fun y => ((G y.1).part 0 b, (rdR p I c ε x (readHalf p I c ε y.2)).map rot) with hf
  have h2 : Measurable fun y : DiskPair => (G y.1).part 0 (b : ℝ) :=
    CurveMeas.measurable_part.comp (f := fun y : DiskPair => (G y.1, (0 : ℝ), (b : ℝ)))
      ((hG.comp measurable_fst).prodMk (measurable_const.prodMk measurable_const))
  have h3 : Measurable fun y : DiskPair => (rdR p I c ε x (readHalf p I c ε y.2)).map rot := (lineR_meas hp hI ht h.1).comp measurable_snd
  have h1 : Measurable f := h2.prodMk h3
  have h4 := (N63_1Fin.null_subarc (μ.map f)).preimage (Measurable.quasiMeasurePreserving h1 μ)
  refine h4.congr (Eventually.of_forall fun y => propext ⟨fun h' => ⟨h.1, h.2.1, h.2.2, h'⟩, fun h' => h'.2.2.2⟩)

end IGBlueprint.Lib.N79_1Fed
