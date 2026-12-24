import IGBlueprint.Lib.N11_4SqeStp
import IGBlueprint.Lib.N11_4SqeInn
import IGBlueprint.Lib.N11_4RfcLus
import IGBlueprint.Lib.N11_4StrokesUp
import IGBlueprint.Lib.N56_3FinStrand

/-! # Node 11.4, the strokes: the law of the arcs of an antichain is the law of the records

`stopOf_valid`; `arc_law`: for a Borel antichain `Q` of simple arcs off the gates the law of the beginning in `Q` is the picture of the law of the
records for the stop at `Kq P Q`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_3Fin (phys_cont ae_fine_path ae_trace_half)
open IGBlueprint.Lib.N11_4Gate (inner_closed)
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N11_4Rdd2 (Ana)

/-- **The stop at a Borel antichain.** -/
theorem stopOf_valid {Q : Set Curve} (mQ : MeasurableSet Q) (hQ : Anti Q) : (stopOf Q).Valid := by
  have := N56_3Fin.borel_curve
  have hG : MeasurableSet {p : Curve × Curve | p.1 ∈ Q ∧ p.1.Prefix p.2} := (measurable_fst mQ).inter N11_4Strokes.measurableSet_prefix
  have e : (stopOf Q).hits = Prod.snd '' {p : Curve × Curve | p.1 ∈ Q ∧ p.1.Prefix p.2} := by
    ext c
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨(x, c), ⟨h1, h2⟩, rfl⟩, fun ⟨p, ⟨h1, h2⟩, h3⟩ => ⟨p.1, h1, h3 ▸ h2⟩⟩
  have mH : MeasurableSet (stopOf Q).hits := by
    rw [e]
    refine hG.image_of_measurable_injOn measurable_snd ?_
    rintro ⟨x, c⟩ ⟨h1, h2⟩ ⟨y, c'⟩ ⟨h3, h4⟩ (rfl : c = c')
    exact Prod.ext (hQ.eq h1 h3 h2 h4) rfl
  refine ⟨mH, ?_, fun c hc => ?_⟩
  · refine measurable_of_restrict_of_restrict_compl mH ?_ ?_
    · refine N11_4Rfc.meas_graph mH.ana (R := {p | p.2 ∈ Q ∧ p.2.Prefix (p.1 : Curve)}) ?_ ?_
      · exact MeasurableSet.ana ((measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst)) hG)
      · rintro ⟨c, hc⟩ y
        refine ⟨fun h => (cut_eq hQ h.1 h.2).symm, fun h => ?_⟩
        rw [h]; exact cut_spec hc
    · have e2 : ((stopOf Q).hitsᶜ.domRestrict (stopOf Q).cut) = ((↑) : ((stopOf Q).hitsᶜ : Set Curve) → Curve) := funext fun c => dite_eq_right c.2
      rw [e2]; exact measurable_subtype_coe
  · obtain ⟨h1, h2⟩ := cut_spec hc
    exact ⟨h2, fun d hd => ⟨⟨_, h1, hd⟩, cut_eq hQ h1 hd⟩⟩

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {Q : Set Curve}

/-- The picture as a Borel map. -/
def phB (P : Partition n) : Curve → Curve := mapOnTrace (closure half) (P.d.f ∘ P.core)

theorem meas_phB (h : P.valid N B δ) : Measurable (phB P) := measurable_mapOnTrace isClosed_closure.isCompact (phys_cont h)

theorem phB_eq {e : Curve} (he : e.trace ⊆ closure half) : phB P e = P.physical e := mapOnTrace_apply he

theorem meas_kq (h : P.valid N B δ) (mQ : MeasurableSet Q) : MeasurableSet (Kq P Q) := by
  refine (congrArg MeasurableSet (Set.ext fun e => ?_)).mp (meas_inner.inter (meas_phB h mQ))
  refine and_congr_right fun he => ?_
  show phB P e ∈ Q ↔ _
  rw [phB_eq (inner_closed he)]

/-- **The law of the arcs.** -/
theorem arc_law (hk : ordinary k) (hδ : 0 < δ) (h : P.valid N B δ) (mQ : MeasurableSet Q) (hQ : Anti Q) (hs : ∀ σ ∈ Q, σ.Simple)
    (hd : ∀ σ ∈ Q, Disjoint σ.trace (⋃ i, P.place i '' withRails)) :
    ((P.records k (stopOf (Kq P Q))).restrict (Kq P Q)).map P.physical = ((P.d.law k).restrict (stopOf Q).hits).map (stopOf Q).cut := by
  set S := stopOf (Kq P Q) with hS
  have mK := meas_kq h mQ
  have hSv : S.Valid := stopOf_valid mK (kq_anti h hQ)
  have hSQ := stopOf_valid mQ hQ
  have hw : P.d.w.ready := h.1.1
  obtain ⟨r1, r2, -⟩ := N11_1Rep.read N11_1Rep.conv k δ B n N hk hδ P S h hSv
  have hfm : AEMeasurable (fun c : Curve => c.map P.d.f) (chordal k P.d.w) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact h.1.2.1.2 (ae_trace_half hk hw)
  have e1 : ((P.records k S).restrict (Kq P Q)).map P.physical = ((P.records k S).restrict (Kq P Q)).map (phB P) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem mK] with e he
    exact (phB_eq (inner_closed he.1)).symm
  rw [e1]
  ext A hA
  have hphm := meas_phB h
  have hB : MeasurableSet (phB P ⁻¹' A ∩ Kq P Q) := (hphm hA).inter mK
  have hC : MeasurableSet ((stopOf Q).cut ⁻¹' A ∩ (stopOf Q).hits) := (hSQ.2.1 hA).inter hSQ.1
  rw [Measure.map_apply hphm hA, Measure.restrict_apply (hphm hA), Measure.map_apply hSQ.2.1 hA, Measure.restrict_apply (hSQ.2.1 hA)]
  unfold Partition.records
  rw [Measure.map_apply_of_aemeasurable r2 hB, Measure.restrict_apply₀ (r2.nullMeasurableSet_preimage hB)]
  show _ = ((chordal k P.d.w).map fun c => c.map P.d.f) _
  rw [Measure.map_apply_of_aemeasurable hfm hC]
  refine measure_congr ?_
  filter_upwards [ae_fine_path hk hw, ae_trace_half hk hw] with c ⟨a, ha, e, _⟩ hch
  refine propext ⟨fun ⟨⟨q1, q2⟩, q3⟩ => ?_, fun ⟨q1, q2⟩ => ?_⟩
  · obtain ⟨p1, p2⟩ := path_from h hch q3 q2
    have q1 : phB P (P.read S c) ∈ A := q1
    rw [phB_eq (inner_closed q2.1)] at q1
    refine ⟨?_, ⟨_, p1, p2⟩⟩
    show (stopOf Q).cut (c.map P.d.f) ∈ A
    rw [cut_eq hQ p1 p2]; exact q1
  · obtain ⟨p1, p2⟩ := cut_spec (show c.map P.d.f ∈ (stopOf Q).hits from q2)
    have q1 : (stopOf Q).cut (c.map P.d.f) ∈ A := q1
    rw [← e] at p2 p1 q1 ⊢
    obtain ⟨b1, b2, b3⟩ := path_to h hQ ha.reg ha.simple.1 p1 (hs _ p1) (hd _ p1) p2
    refine ⟨⟨?_, b2⟩, b1⟩
    show phB P (P.read S a.path) ∈ A
    rw [phB_eq (inner_closed b2.1), b3]; exact q1

end IGBlueprint.Lib.N11_4Sqe
