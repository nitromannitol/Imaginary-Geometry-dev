import IGBlueprint.Lib.N79_1FedSnfSft
import IGBlueprint.Lib.N79_1FedSndRdy
import IGBlueprint.Lib.N79_1FedZrd

/-!
# Second line of node 79.1: the readers of the edge lines

`stp`: the steps of the edge plus `p.d`. `rdS`: the function of `edgeLine` for the second line, for the field shifted back by `p.d`, constant where its value leaves the half disc.
`rdS_reads`: it reads the lines of angle 0 of the steps `stp`. `read_shift`, `edgeLine_rdS`: the way back to the field of the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1Edge (halfBall rot halfD)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {r₁ : ℝ} {c ε : ℚ} {x : ℝ}

/-- The steps of the edge plus `p.d`. -/
def stp (p : PairParameters) (I : AnnularCut) (c ε : ℝ) : Steps := (I.edgeSteps p c ε).withHeight p.d

theorem stp_valid (p : PairParameters) (I : AnnularCut) (c ε : ℝ) : (stp p I c ε).valid := N43_3Fin.valid_height (N79_1PosSta.edgeSteps_spec p I c ε).1 _

theorem stp_value (p : PairParameters) (I : AnnularCut) (c ε : ℝ) {x : ℝ} (hx : x ∉ (stp p I c ε).changes) :
    (stp p I c ε).value x = I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x))) + π*chi p.q/2 + p.d := by
  show (I.edgeSteps p c ε).value x + p.d = _
  rw [(N79_1PosSta.edgeSteps_spec p I c ε).2 x hx]

theorem stp_word (hp : p.good) (c ε x : ℝ) : (stp p I c ε).word p.q x 0 = (I.edgeSteps p c ε).word p.q x (pathAngle p true) :=
  word_shift (N79_1PosSta.edgeSteps_spec p I c ε).1 p.q x (by rw [zero_mul, add_zero, N79_1FedSnd.angle_true hp])

/-- The data of an edge line of the second line. -/
structure OkS (p : PairParameters) (I : AnnularCut) (r₁ : ℝ) (c ε : ℚ) (x : ℝ) : Prop where
  pos : 0 < ε
  small : 2 * (ε : ℝ) < min π I.modulus
  lt : (ε : ℝ) < r₁
  near : |x - c| < ε
  ready : ((stp p I c ε).word p.q (-x) 0).ready

/-- The function of `edgeLine`, constant where its value leaves the half disc. -/
def rd0 (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (x : ℝ) (g : Fld (halfDisc c ε)) : Curve :=
  if (Classical.epsilon (I.EdgeVersion p true c ε x) g).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε then
    Classical.epsilon (I.EdgeVersion p true c ε x) g else Curve.const (pt 0)

/-- The same for the field shifted back by `p.d`. -/
def rdS (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (x : ℝ) (g : Fld (halfDisc c ε)) : Curve := rd0 p I c ε x (IGBlueprint.shift g (-p.d))

theorem versionS_spec (hp : p.good) (h : OkS p I r₁ c ε x) :
    I.EdgeVersion p true c ε x (Classical.epsilon (I.EdgeVersion p true c ε x)) :=
  Classical.epsilon_spec (HalfDiscLine.exists_stopped_line_reader hp.1 (N79_1PosSta.edgeSteps_spec p I c ε).1 (-x) (pathAngle p true)
    c ε (stp_word (I := I) hp c ε (-x) ▸ h.ready) (by rw [show -x + c = -(x - c) by ring, abs_neg]; exact h.near))

theorem rd0_reads (hp : p.good) (h : OkS p I r₁ c ε x) : Measurable (rd0 p I c ε x) ∧ ∀ᵐ h ∂(I.edgeSteps p c ε).law,
      rd0 p I c ε x (restrictField (halfDisc c ε) h) =
        ((I.edgeSteps p c ε).line p.q (-x) (pathAngle p true) h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℝ)‖ < ε})ᶜ := by
  obtain ⟨hm, he⟩ := versionS_spec hp h
  have hrdy := stp_word (I := I) hp c ε (-x) ▸ h.ready
  obtain ⟨hv, -⟩ := N79_1PosSta.edgeSteps_spec p I c ε
  refine ⟨Measurable.ite (hm (IGBlueprint.Lib.N79_1Graphs.measurableSet_trace_subset (closed_ball c ε))) hm measurable_const, ?_⟩
  have hlaw := N79Transfer.field_law hp.1.1 hv (-x) (pathAngle p true) hrdy
  have h2 := ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ N79_1PosSta.ae_graph hp.1 hrdy)
  filter_upwards [he, h2] with g e1 e3
  have hin : (Classical.epsilon (I.EdgeVersion p true c ε x) (restrictField (halfDisc c ε) g)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
    rw [e1]
    refine through_in (closed_ball c ε) ?_ ?_
    · rw [compl_compl]
      refine image_mono fun ζ hζ => ?_
      rw [mem_closedBall_iff_norm, sub_neg_eq_add]; exact hζ.2.le
    · have e4 : (I.edgeSteps p c ε).line p.q (-x) (pathAngle p true) g = (graphPath p.q ((I.edgeSteps p c ε).word p.q (-x) (pathAngle p true))
          (N79Transfer.shift p.q (-x) (pathAngle p true) g)).map (translate ((-x : ℝ) : ℂ)) := by rw [hlaw.2 g]
      have h0 : ((I.edgeSteps p c ε).line p.q (-x) (pathAngle p true) g).run 0 = pt ((-x : ℝ) : ℂ) := by
        have := N6_3Fin.map_start_of (N30_2Trace.continuous_translate ((-x : ℝ) : ℂ)) (graphPath p.q ((I.edgeSteps p c ε).word p.q (-x) (pathAngle p true))
          (N79Transfer.shift p.q (-x) (pathAngle p true) g))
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
  show rd0 p I c ε x _ = _
  unfold rd0
  rw [ite_eq_left hin]; exact e1

theorem disc_le (c ε : ℝ) : halfDisc c ε ≤ hWin := fun ζ hζ => (disc_im (c := c) (ε := ε) (show ζ ∈ points (halfDisc c ε) from hζ)).1

theorem rdS_reads (hp : p.good) (h : OkS p I r₁ c ε x) : Reads p.q (stp p I c ε) c ε x (rdS p I c ε x) := by
  obtain ⟨hm, he⟩ := rd0_reads hp h
  have hv := (N79_1PosSta.edgeSteps_spec p I c ε).1
  refine ⟨hm.comp (meas_shift _), ?_⟩
  have e : (I.edgeSteps p c ε).law = (stp p I c ε).law.map (fun g => IGBlueprint.shift g (-p.d)) := by
    unfold stp
    rw [← N63_3Fin.law_shift hv, Measure.map_map (meas_shift _) (meas_shift _)]
    refine (Measure.map_id.symm.trans ?_)
    congr 1
    funext g; exact (shift_neg g p.d).symm
  rw [e] at he
  filter_upwards [ae_of_ae_map (meas_shift _).aemeasurable he] with g hg
  show rd0 p I c ε x (IGBlueprint.shift (restrictField _ g) (-p.d)) = _
  rw [← N14_1.restrictField_shift_H (disc_le c ε), hg]
  congr 1
  rw [← line_shift hv p.q (-x) (N79_1FedSnd.angle_true hp).symm]
  have : IGBlueprint.shift (IGBlueprint.shift g (-p.d)) p.d = g := by have := shift_neg g (-p.d); rwa [neg_neg] at this
  rw [this]; rfl

/-- The reading in the half disc commutes with the constants. -/
theorem read_shift (hI : I.marked) (ht : TipRead I) (hε : 2 * (ε : ℝ) < min π I.modulus) (φ : DiskField) (u : ℝ) :
    readHalf p I c ε (IGBlueprint.shift φ u) = IGBlueprint.shift (readHalf p I c ε φ) u := by
  obtain ⟨hd, hn, hinj⟩ : DifferentiableOn ℂ (stubMap I) I.openStrip ∧ (∀ w ∈ I.openStrip, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ I.openStrip, ∀ w' ∈ I.openStrip, stubMap I w = stubMap I w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) :=
    ⟨(ref_read I hI ht).1, (ref_read I hI ht).2.1, (ref_read I hI ht).2.2.2.1⟩
  obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, -, -⟩, ⟨hbl, -⟩, -⟩ := ref_data hI ht
  have hm : MapsTo (fun ζ : ℂ => -Complex.I * ζ) (points (halfDisc c ε)) I.openStrip := fun ζ hζ => disc_strip hε hζ
  have h1 := N21_2Fin.pullAdd_shift (V := halfDisc c ε) (U := dWin) (f := fun ζ => stubMap I (-Complex.I*ζ))
    (hd.comp (differentiable_id.const_mul _).differentiableOn hm) (fun ζ hζ ζ' hζ' e => by
      refine N79_1PosSta.edge_inj (c := c) hI hε (disc_sub hζ) (disc_sub hζ') ?_
      obtain ⟨j, hj⟩ := hinj _ (hm hζ) _ (hm hζ') e
      show value (I.logPoint (-Complex.I * ζ)) = value (I.logPoint (-Complex.I * ζ'))
      rw [show -Complex.I * ζ' = _ from hj, log_period]) (fun ζ hζ => by
      show stubMap I (-Complex.I * ζ) ∈ interior (ball (0 : ℂ) 1)
      rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
      exact hn _ (hm hζ)) (g := fun ζ => (refWord p I).strength p.q * refArg I (-Complex.I*ζ) - chi p.q * refTurn I (-Complex.I*ζ) + π*chi p.q/2)
    (((continuousOn_const.mul (hac.comp (by fun_prop) hm)).sub (continuousOn_const.mul (hbl.comp (by fun_prop) hm))).add continuousOn_const)
    u 0 (fun v _ => (sub_zero _).symm) φ
  rw [sub_zero] at h1
  exact h1

/-- Where the reader is not constant, the edge line is its turned image. -/
theorem edgeLine_rd0 {h : Fld I.window} (hin : (Classical.epsilon (I.EdgeVersion p true c ε x) (I.edgeField p h c ε)).trace ⊆
    pt '' closedBall (-((c : ℝ) : ℂ)) ε) : I.edgeLine p true c ε x h = (rd0 p I c ε x (I.edgeField p h c ε)).map rot := by
  unfold rd0
  rw [ite_eq_left hin]
  exact N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (hin ⟨t, ht, rfl⟩)

/-- The edge line of the disk field. -/
theorem lineS_meas (hp : p.good) (hI : I.marked) (ht : TipRead I) (h : OkS p I r₁ c ε x) :
    Measurable fun φ : DiskField => (rdS p I c ε x (readHalf p I c ε φ)).map rot :=
  (N79_1PosSta.meas_map N79_1Edge.continuous_rot).comp ((rdS_reads hp h).1.comp (readHalf_meas hI ht h.small))

end IGBlueprint.Lib.N79_1FedSnf
