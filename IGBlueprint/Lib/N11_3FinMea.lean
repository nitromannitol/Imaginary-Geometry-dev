import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N11_3FinArr
import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.CurveMeasCore

/-! # Node 11.3: the pieces of a path in the box are measurable -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint
open IGBlueprint.Lib.N10_9Fin (aft measurable_aft after_eq)

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem meas_rev : Measurable fun c : Curve => c.rev := N12_1Fin.measurable_rev

theorem through_pre (z : Curve) (A : Set Sph) : (z.through A).Prefix z := ⟨_, N15_3G1Cut.firstTime_mem z A, rfl⟩

/-- The rest after the first hit. -/
theorem meas_rest {f : Curve → Curve} (hf : Measurable f) {A : Set Sph} (hA : IsClosed A) :
    Measurable fun z => (f z).after ((f z).through A) := by
  have e : (fun z => (f z).after ((f z).through A)) = fun z => aft (f z, (f z).through A) :=
    funext fun z => after_eq (through_pre _ A)
  rw [e]
  exact measurable_aft.comp (hf.prodMk ((N37_3.measurable_through hA).comp hf))

variable {E : EndBox} (hE : E.valid)
include hE

theorem meas_toW : Measurable E.toW := N37_3.measurable_through (w_closed hE)

theorem meas_fromW : Measurable E.fromW := meas_rest measurable_id (w_closed hE)

theorem meas_crossing : Measurable E.crossing :=
  meas_rev.comp ((N37_3.measurable_through (v_closed hE)).comp (meas_rev.comp (meas_toW hE)))

theorem toV_eq (z : Curve) : E.toV z = ((E.toW z).rev.after ((E.toW z).rev.through E.v)).rev := by
  unfold EndBox.toV EndBox.crossing; rw [N14_1.rev_rev_curve]

theorem meas_toV : Measurable E.toV := by
  rw [show E.toV = fun z => _ from funext (toV_eq hE)]
  exact meas_rev.comp (meas_rest (meas_rev.comp (meas_toW hE)) (v_closed hE))

omit hE

theorem meas_miss {A : Set Sph} (hA : IsClosed A) : MeasurableSet {c : Curve | Disjoint c.trace A} := N19_1Rep.meas_miss hA

theorem meas_exterior (hE : E.valid) : MeasurableSet {c : Curve | E.exterior c} := by
  refine (meas_finish (v_closed hE)).inter (meas_miss ?_)
  have h1 : IsCompact {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2} :=
    frame_compact.inter_right ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  exact (h1.image_of_continuousOn (hE.1.mono fun _ hz => hz.1)).isClosed

variable {D : BoxData} {N : ℕ} {H : ℝ}

theorem front_arcs (hD : D.valid N H) : Arcs D.box.w {c | D.front c} := by
  have hE := hD.1
  have hK : MeasurableSet D.K := hD.2.2.2.2.2.2.1.1
  refine ⟨w_closed hE, ?_, fun x h => h.1.symm, fun x h => h.2.1, fun x h => ?_⟩
  · have h1 : MeasurableSet {c : Curve | c = D.box.toW c} := measurableSet_eq_fun measurable_id (meas_toW hE)
    exact h1.inter ((meas_finish (w_closed hE)).inter (((meas_crossing hE) hK).inter
      (((meas_rev.comp (meas_toV hE)) (meas_follows hD.2.2.1)).inter ((meas_toV hE) (meas_exterior hE)))))
  · have h1 := disjoint_left.1 (hD.2.2.2.2.2.2.2.2.2.2.2.1 _ h.2.2.2.1)
    obtain ⟨T, σ, c, -, -⟩ := exists_cut hE x
    have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
    rw [c.toV, seg_rev (run_cont x) I0 hσ] at h1
    exact h1 (mem_seg (run_cont x) I0 hσ ⟨le_rfl, hσ.1⟩).2

theorem meas_segment (hD : D.valid N H) : Measurable D.segment :=
  (N37_3.measurable_through (w_closed hD.1)).comp meas_rev

theorem rear_arcs (hD : D.valid N H) : Arcs D.box.v {c | D.rear c} := by
  have hE := hD.1
  have hK : MeasurableSet D.K := hD.2.2.2.2.2.2.1.1
  refine ⟨v_closed hE, ?_, fun x h => h.1.symm, fun x h => h.2.1, fun x h => ?_⟩
  · have h1 : MeasurableSet {c : Curve | c = c.through D.box.v} :=
      measurableSet_eq_fun measurable_id (N37_3.measurable_through (v_closed hE))
    exact h1.inter ((meas_finish (v_closed hE)).inter (((meas_segment hD) hK).inter
      ((meas_rest meas_rev (w_closed hE)) (meas_follows hD.2.2.2.2.1))))
  · have h1 := disjoint_left.1 (hD.2.2.2.2.2.2.2.2.2.2.2.2.2 _ h.2.2.2)
    have hx := run_cont x
    obtain ⟨u, hu, -, -, a3⟩ := seg_through hx I1 I0 (w_closed hE)
    have hT := mid_mem I1 I0 hu
    have e0 : x.rev = seg x.run 1 0 := by conv_lhs => rw [seg_run x, seg_rev hx I0 I1]
    rw [e0, a3, rest_down hx I0 I1 ⟨hT.1, hT.2⟩] at h1
    exact h1 (mem_seg hx I0 hT ⟨le_rfl, hT.1⟩).2

theorem meas_Fwd (hD : D.valid N H) : MeasurableSet (Fwd D) :=
  ((meas_toW hD.1) (front_arcs hD).meas).inter ((meas_fromW hD.1) (meas_follows hD.2.2.2.2.1))

theorem meas_Bwd (hD : D.valid N H) : MeasurableSet (Bwd D) :=
  ((N37_3.measurable_through (v_closed hD.1)) (rear_arcs hD).meas).inter
    ((meas_rest measurable_id (v_closed hD.1)) (meas_follows hD.2.2.1))

/-- The three pieces of a path as a record. -/
def recd (D : BoxData) (z : Curve) : BoxRecord := (D.box.crossing z, (D.box.toV z).rev, D.box.fromW z)

theorem meas_recd (hD : D.valid N H) : Measurable (recd D) :=
  (meas_crossing hD.1).prodMk ((meas_rev.comp (meas_toV hD.1)).prodMk (meas_fromW hD.1))

theorem meas_frontOf : Measurable BoxData.frontOf :=
  CurveMeas.measurable_join.comp ((meas_rev.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)

theorem frontOf_recd (hD : D.valid N H) (z : Curve) : BoxData.frontOf (recd D z) = D.box.toW z := by
  unfold BoxData.frontOf recd
  rw [N14_1.rev_rev_curve, toV_join hD.1]

theorem recd_admitted (hD : D.valid N H) {z : Curve} (h : z ∈ Fwd D) (h1 : z.finish = D.fixed.launch) :
    D.admitted (recd D z) := by
  obtain ⟨a1, a2, -⟩ := fromW_start hD.1 z
  unfold BoxData.admitted
  rw [frontOf_recd hD, crossing_toW hD.1, toV_toW hD.1]
  exact ⟨h.1, rfl, (N14_1.rev_rev_curve _).symm, a1, a2.trans h1, h.2⟩

end

end IGBlueprint.Lib.N11_3Fin
