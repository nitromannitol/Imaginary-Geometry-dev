import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N11_3WidStp

/-! # Node 11.3 for wider gates: the laws of the arcs up to the first hit of a set -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinFin hiding Same Same.symm common_sub core_bij core_closed core_cont
  core_image core_inj core_zero dom_point excl_iff excl_imp fw gate_right left_limit leg near_common
  point_dom rect_rails right_limit same_gate same_record stay_core wall_closed wall_iff wall_imp
  wall_sub
open IGBlueprint.Lib.Wid.N11_1FinFin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)
open IGBlueprint.Lib.N11_1Rep (meas_sub)
open IGBlueprint.Lib.Wid.N11_1Rep (all)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

variable {n N : ℕ} {k δ B : ℝ} {P : Partition n} {Z : Set Sph} {Φ : Set Curve}

theorem kp_meas (h : P.valid N B δ) (hΦ : MeasurableSet Φ) : MeasurableSet (Kp P Φ) := by
  have h1 := measurable_mapOnTrace half_compact (phys_cont h) hΦ
  convert (meas_sub (isClosed_closure (s := half))).inter h1 using 1
  ext e
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, by rw [mem_preimage, mapOnTrace_apply a]; exact b⟩
  · rintro ⟨a, b⟩
    rw [mem_preimage, mapOnTrace_apply a] at b
    exact ⟨a, b⟩

/-- **The law of the arcs.** -/
theorem stop_law (hk : ordinary k) (hδ : 0 < δ) (h : P.valid N B δ) (hΦ : Arcs Z Φ) (hs : Shd P Φ) :
    ((P.d.law k).map fun c => c.through Z).restrict Φ =
      ((P.records k (setStop (Zc P Z))).restrict (Kp P Φ)).map P.physical := by
  set S := setStop (Zc P Z) with hS
  have hSv : S.Valid := setStop_valid (Zc_closed h hΦ.closed)
  have hw : P.d.w.ready := h.1.1
  obtain ⟨r1, r2, -⟩ := all.read all.conv k δ B n N hk hδ P S h hSv
  have hfm : AEMeasurable (fun c : Curve => c.map P.d.f) (chordal k P.d.w) :=
    N17_2Chart.aemeasurable_map half_compact h.1.2.1.2 (ae_trace_half hk hw)
  have hthr : Measurable fun c : Curve => c.through Z := N37_3.measurable_through hΦ.closed
  have hg : AEMeasurable (fun c : Curve => (c.map P.d.f).through Z) (chordal k P.d.w) := hthr.comp_aemeasurable hfm
  have hKp := kp_meas h hΦ.meas
  set ph := mapOnTrace (closure half) (P.d.f ∘ P.core) with hph
  have hphm : Measurable ph := measurable_mapOnTrace half_compact (phys_cont h)
  have e1 : ((P.records k S).restrict (Kp P Φ)).map P.physical = ((P.records k S).restrict (Kp P Φ)).map ph := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hKp] with e he
    exact (mapOnTrace_apply he.1).symm
  have e2 : (P.d.law k).map (fun c => c.through Z) = (chordal k P.d.w).map fun c => (c.map P.d.f).through Z := by
    show ((chordal k P.d.w).map fun c => c.map P.d.f).map _ = _
    rw [AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable hfm]; rfl
  rw [e1, e2]
  ext A hA
  have hB : MeasurableSet (ph ⁻¹' A ∩ Kp P Φ) := (hphm hA).inter hKp
  rw [Measure.restrict_apply hA, Measure.map_apply_of_aemeasurable hg (hA.inter hΦ.meas), Measure.map_apply hphm hA,
    Measure.restrict_apply (hphm hA)]
  unfold Partition.records
  rw [Measure.map_apply_of_aemeasurable r2 hB, Measure.restrict_apply₀ (r2.nullMeasurableSet_preimage hB)]
  refine measure_congr ?_
  filter_upwards [ae_fine_path hk hw] with c ⟨a, ha, e, _⟩
  obtain ⟨p1, p2⟩ := stop_path h hΦ hs ha.reg ha.simple.1
  rw [← hS] at p1 p2
  refine propext ⟨fun ⟨q1, q2⟩ => ?_, fun ⟨⟨q1, q2⟩, q3⟩ => ?_⟩
  · rw [← e] at q1 q2 ⊢
    have q3 := p1.1 q2
    refine ⟨⟨?_, q3.2⟩, q3.1⟩
    show ph (P.read S a.path) ∈ A
    rw [hph, mapOnTrace_apply q3.2.1]
    have := p2 q2
    unfold Partition.physical at this
    rw [this]; exact q1
  · rw [← e] at q1 q2 q3 ⊢
    have q4 := p1.2 ⟨q3, q2⟩
    refine ⟨?_, q4⟩
    have q5 : ph (P.read S a.path) ∈ A := q1
    rw [hph, mapOnTrace_apply q2.1] at q5
    have := p2 q4
    unfold Partition.physical at this
    show (a.path.map P.d.f).through Z ∈ A
    rw [← this]; exact q5

end IGBlueprint.Lib.Wid.N11_3Fin
