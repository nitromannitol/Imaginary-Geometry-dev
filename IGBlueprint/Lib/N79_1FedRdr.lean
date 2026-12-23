import IGBlueprint.Lib.N79_1FedFld
import IGBlueprint.Lib.N79_1PosStaLaw
import IGBlueprint.Lib.N15_3Sole

/-!
# `follows_edge` of node 79.1: the readers of the edge lines

`rdr`: the function of `edgeLine`, changed to a constant curve where its value leaves the half disc. `rdr_reads`: it still gives the line of the
steps. `rdr_meas`: the edge line of the disk field is measurable.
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

variable {p : PairParameters} {I : AnnularCut} {r₁ : ℝ} {c ε x : ℚ}

/-- The data of an edge line with rational height. -/
structure OkT (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (c ε x : ℚ) : Prop where
  pos : 0 < ε
  small : 2 * (ε : ℝ) < min π I.modulus
  lt : (ε : ℝ) < r₁
  near : |(x : ℝ) - c| < ε
  ready : ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) 0).ready

/-- The function of `edgeLine`, constant where its value leaves the half disc. -/
def rdr (p : PairParameters) (I : AnnularCut) (c ε x : ℚ) (g : Fld (halfDisc c ε)) : Curve :=
  if (Classical.epsilon (I.EdgeVersion p false c ε x) g).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε then
    Classical.epsilon (I.EdgeVersion p false c ε x) g else Curve.const (pt 0)

theorem closed_ball (c ε : ℝ) : IsClosed (pt '' closedBall (-(c : ℂ)) ε) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem version_spec (hp : p.good) (h : OkT p I r₁ c ε x) :
    I.EdgeVersion p false c ε x (Classical.epsilon (I.EdgeVersion p false c ε x)) :=
  Classical.epsilon_spec (HalfDiscLine.exists_stopped_line_reader hp.1 (N79_1PosSta.edgeSteps_spec p I c ε).1 (-(x : ℝ)) (pathAngle p false)
    c ε h.ready (by rw [show -(x : ℝ) + c = -(x - c) by ring, abs_neg]; exact h.near))

/-- A curve stopped when it leaves a set stays in the closure. -/
theorem through_in {C : Curve} {A K : Set Sph} (hK : IsClosed K) (hA : Aᶜ ⊆ K) (h0 : C.run 0 ∈ K) : (C.through A).trace ⊆ K := by
  rw [N15_3Acc.trace_through_eq]
  rintro _ ⟨t, ht, rfl⟩
  have hT := N15_3G1Cut.firstTime_mem C A
  have h1 : ∀ u ∈ Ico (0:ℝ) (C.firstTime A), C.run u ∈ K := fun u hu => hA fun h2 =>
    absurd (IGBlueprint.Lib.N6_3MeetEvent.firstTime_le ⟨hu.1, hu.2.le.trans hT.2⟩ h2) (not_le.2 hu.2)
  rcases ht.2.lt_or_eq with h | h
  · exact h1 t ⟨ht.1, h⟩
  · rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3]; exact h0
    · have hc : ContinuousWithinAt C.run (Iio t) t := (N17_2Window.continuous_run C).continuousAt.continuousWithinAt
      refine hK.mem_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsLT h3] with u hu using h1 u ⟨hu.1.le, h ▸ hu.2⟩

theorem rdr_reads (hp : p.good) (h : OkT p I r₁ c ε x) : Reads p.q (I.edgeSteps p c ε) c ε x (rdr p I c ε x) := by
  obtain ⟨hm, he⟩ := version_spec hp h
  obtain ⟨hv, -⟩ := N79_1PosSta.edgeSteps_spec p I c ε
  refine ⟨Measurable.ite (hm (IGBlueprint.Lib.N79_1Graphs.measurableSet_trace_subset (closed_ball c ε))) hm measurable_const, ?_⟩
  have hlaw := N79Transfer.field_law hp.1.1 hv (-(x : ℝ)) (pathAngle p false) h.ready
  have h2 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ N79_1PosSta.ae_graph hp.1 h.ready)
  filter_upwards [he, h2] with g e1 e3
  have hin : (Classical.epsilon (I.EdgeVersion p false c ε x) (restrictField (halfDisc c ε) g)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
    rw [e1]
    refine through_in (closed_ball c ε) ?_ ?_
    · rw [compl_compl]
      refine image_mono fun ζ hζ => ?_
      rw [mem_closedBall_iff_norm, sub_neg_eq_add]; exact hζ.2.le
    · have e4 : (I.edgeSteps p c ε).line p.q (-(x : ℝ)) (pathAngle p false) g = (graphPath p.q ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) (pathAngle p false))
          (N79Transfer.shift p.q (-(x : ℝ)) (pathAngle p false) g)).map (translate ((-(x : ℝ) : ℝ) : ℂ)) := by rw [hlaw.2 g]
      have h0 : ((I.edgeSteps p c ε).line p.q (-(x : ℝ)) (pathAngle p false) g).run 0 = pt ((-(x : ℝ) : ℝ) : ℂ) := by
        have := N6_3Fin.map_start_of (N30_2Trace.continuous_translate ((-(x : ℝ) : ℝ) : ℂ)) (graphPath p.q ((I.edgeSteps p c ε).word p.q (-(x : ℝ)) (pathAngle p false))
          (N79Transfer.shift p.q (-(x : ℝ)) (pathAngle p false) g))
        rw [e4]
        show Curve.start _ = _
        rw [this]
        refine (congrArg (translate ((-(x : ℝ) : ℝ) : ℂ)) e3.2.1).trans ?_
        show pt (0 + ((-(x : ℝ) : ℝ) : ℂ)) = _; rw [zero_add]
      rw [h0]
      refine mem_image_of_mem _ ?_
      rw [mem_closedBall_iff_norm, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        show -(x : ℝ) + c = -(x - c) by ring, abs_neg]
      exact h.near.le
  show rdr p I c ε x _ = _
  unfold rdr
  rw [ite_eq_left hin]; exact e1

/-- Where the reader is not constant, the edge line is its turned image. -/
theorem edgeLine_rdr {h : Fld I.window} (hin : (Classical.epsilon (I.EdgeVersion p false c ε x) (I.edgeField p h c ε)).trace ⊆
    pt '' closedBall (-((c : ℝ) : ℂ)) ε) : I.edgeLine p false c ε x h = (rdr p I c ε x (I.edgeField p h c ε)).map rot := by
  unfold rdr
  rw [ite_eq_left hin]
  exact N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (hin ⟨t, ht, rfl⟩)

/-- The disk field is read measurably in the half disc. -/
theorem readHalf_meas (hI : I.marked) (ht : TipRead I) (hε : 2 * (ε : ℝ) < min π I.modulus) : Measurable (readHalf p I c ε) := by
  obtain ⟨hd, hn, hinj⟩ : DifferentiableOn ℂ (stubMap I) I.openStrip ∧ (∀ w ∈ I.openStrip, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ I.openStrip, ∀ w' ∈ I.openStrip, stubMap I w = stubMap I w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) :=
    ⟨(ref_read I hI ht).1, (ref_read I hI ht).2.1, (ref_read I hI ht).2.2.2.1⟩
  obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, -, -⟩, ⟨hbl, -⟩, -⟩ := ref_data hI ht
  have hm : MapsTo (fun ζ : ℂ => -Complex.I * ζ) (points (halfDisc c ε)) I.openStrip := fun ζ hζ => disc_strip hε hζ
  refine N79Transfer.measurable_pull (hd.comp (differentiable_id.const_mul _).differentiableOn hm) ?_ ?_ ?_
  · intro ζ hζ ζ' hζ' e
    refine N79_1PosSta.edge_inj (c := c) hI hε (disc_sub hζ) (disc_sub hζ') ?_
    obtain ⟨j, hj⟩ := hinj _ (hm hζ) _ (hm hζ') e
    show value (I.logPoint (-Complex.I * ζ)) = value (I.logPoint (-Complex.I * ζ'))
    rw [show -Complex.I * ζ' = _ from hj, log_period]
  · intro ζ hζ
    show stubMap I (-Complex.I * ζ) ∈ interior (ball (0 : ℂ) 1)
    rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
    exact hn _ (hm hζ)
  · have h1 : ContinuousOn (fun ζ : ℂ => refArg I (-Complex.I * ζ)) (points (halfDisc c ε)) := hac.comp (by fun_prop) hm
    have h2 : ContinuousOn (fun ζ : ℂ => refTurn I (-Complex.I * ζ)) (points (halfDisc c ε)) := hbl.comp (by fun_prop) hm
    exact ((continuousOn_const.mul h1).sub (continuousOn_const.mul h2)).add continuousOn_const

/-- The edge line of the disk field. -/
theorem line_meas (hp : p.good) (hI : I.marked) (ht : TipRead I) (h : OkT p I r₁ c ε x) :
    Measurable fun φ : DiskField => (rdr p I c ε x (readHalf p I c ε φ)).map rot :=
  (N79_1PosSta.meas_map N79_1Edge.continuous_rot).comp ((rdr_reads hp h).1.comp (readHalf_meas hI ht h.small))

end IGBlueprint.Lib.N79_1Fed
