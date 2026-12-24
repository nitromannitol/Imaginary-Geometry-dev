import IGBlueprint.Lib.N78_KmeGph
import IGBlueprint.Lib.N78_KmvOff
import IGBlueprint.Lib.N78_MvpCvg
import IGBlueprint.Lib.N78_MhdMis
import IGBlueprint.Lib.N7_4FinBS

/-!
# Node 78.1: a chord stopped at a closed set has a run, and so has the last piece of a moving path

`runs_through`: a chord of a `ready` word, stopped at a closed set, is almost surely the path of a run of this word (`E3.IsRunOf`).
`last_piece`: if the rest of a path from the entrance of a disk has the law of a chord of the disk stopped at the outer edge, then almost surely it
starts at the entrance, stays in the closed disk, and has a run in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myc

open IGBlueprint IGBlueprint.E3
open IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N79_1Rul (edge' chart_cont chart_inj chart_strip chart_zero chart_image map_back)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)

attribute [-instance] IGBlueprint.curveTopology

theorem trace_sub (c : Curve) (S : Set Sph) : (c.through S).trace ⊆ c.trace :=
  (N15_3G1Cut.trace_through_subset c S).trans (image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem c S).2))

/-- The curves which have a run of `w` are a Borel set. -/
theorem meas_run (w : Word) : MeasurableSet {c : Curve | ∃ a, IsRunOf w c a} := by
  obtain ⟨G, -, hG, -, h, -⟩ := N78_Kme.exists_reader
  have e : {c : Curve | ∃ a, IsRunOf w c a} = (fun c => (w, c)) ⁻¹' G := by ext c; exact (h (w, c)).symm
  rw [e]; exact (measurable_const.prodMk measurable_id) hG

/-- **A chord stopped at a closed set has a run.** -/
theorem runs_through {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready) {S : Set Sph} (hS : IsClosed S) :
    ∀ᵐ c ∂chordal q w, ∃ a, IsRunOf w (c.through S) a := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw q w (coupled q w) :=
    Classical.epsilon_spec (n2_3.1 q hq.1 w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hF : ∀ᵐ ω ∂e.law, N7_3Fin.Facts w (X ω) := (ae_facts ⟨hq.1, hq.2.le⟩ hw hC hXm hfg).mono fun _ h => h.1
  have hrun : ∀ᵐ ω ∂e.law, ∃ a, IsRunOf w ((X ω).path.through S) a := by
    filter_upwards [hF, hC.2.1.1.2.2.2.2] with ω a b
    have r := run_of a b
    rcases visit_cases' a hS with ⟨T, hT, -, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact ⟨_, run_stop a r hT⟩
    · exact ⟨_, r⟩
  obtain ⟨h1, h2⟩ := N78_Mvp.stop_law hq hw hS (hXm.prodMk hC.2.1.2.1) hlaw
  have h3 := (ae_map_iff h1 (meas_run w)).2 hrun
  have hG := (N15_6.fieldGraph_graphPath hq.1 hw.1).1
  have hthr := N37_3.measurable_through hS
  rw [← h2] at h3
  rw [← N79_1Rul.law_graph hq.1 hw.1]
  exact (ae_map_iff hG.aemeasurable (hthr (meas_run w))).2 (ae_of_ae_map (hthr.comp hG).aemeasurable h3)

/-- A second part with a conditional law which does not depend on the first has this law. -/
theorem law_of_given {ν F : Measure Curve} [IsProbabilityMeasure ν] {f g : Curve → Curve} (h : Given ν f g fun _ => F) : ν.map g = F := by
  ext A hA
  have h1 := h.2.2.2.2 univ A MeasurableSet.univ hA
  rw [Measure.map_apply_of_aemeasurable h.2.1 hA]
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at h1
  exact h1

variable {I : AnnularCut} {D : Chamber}

/-- The word of a chamber is `ready`. -/
theorem word_ready {p : PairParameters} (hp : p.good) {s : Bool} {A : Curve} (h : (I.word p s A D).ordered) : (I.word p s A D).ready :=
  N5_2.ready_of_legal ⟨h, fun s _ hr => N79_1RulMov.cum_word hp s hr⟩

/-- **The last piece of the moving path.** -/
theorem last_piece {q : ℝ} (hq : flowing q) (hD : D.marked) (hpole : pole ∉ closure D.U) {v : Word} (hv : v.ready) {ν : Measure Curve}
    {g : Curve → Curve} (hg : AEMeasurable g ν) (hl : ν.map g = (inChart D.chart (chordal q v)).map fun B => B.through I.oneEdge) :
    ∀ᵐ B ∂ν, (g B).start = D.enter ∧ (g B).trace ⊆ closure D.U ∧ ∃ a, IsRunOf v ((g B).map (InverseOn D.chart (closure half))) a := by
  have hcc := chart_cont hD
  set S : Set Sph := closure half ∩ D.chart ⁻¹' edge' I with hSd
  have hS : IsClosed S := hcc.preimage_isClosed_of_isClosed isClosed_closure (N79_1Rul.isClosed_edge' I)
  have hthr := N37_3.measurable_through hS
  -- the good curves in the chart
  let E : Set Curve := {c | c.trace ⊆ closure half} ∩ ({c | c.start = pt 0} ∩ {c | ∃ a, IsRunOf v c a})
  have hE1 : MeasurableSet {c : Curve | c.trace ⊆ closure half} := N79_1Rul.measurable_trace isClosed_closure
  have hE2 : MeasurableSet {c : Curve | c.start = pt 0} := N4_3Start.measurableSet_start _
  have hE : MeasurableSet E := hE1.inter (hE2.inter (meas_run v))
  have hinj : InjOn (mapK D.chart) E := fun c hc d hd e => by
    rw [mapK_of hc.1, mapK_of hd.1] at e
    rw [← map_back hD hc.1, e, map_back hD hd.1]
  have hB : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hP : MeasurableSet (mapK D.chart '' E) := hE.image_of_measurable_injOn (measurable_mapK hcc) hinj
  -- the law of the piece sees them only
  have h1 : ∀ᵐ d ∂ν.map g, d ∈ mapK D.chart '' E := by
    rw [hl, N79_1Rul.last_law hD hpole hq.1 hv.1]
    refine (ae_map_iff ((N79_1Rul.measurable_edge I).comp (measurable_mapK hcc)).aemeasurable hP).2 ?_
    filter_upwards [runs_through hq hv hS, N3_2.ae_trace hq.1 hv.1, N4_3Start.ae_start hq.1 hv.1 (PathMeasurable.aemeasurable_path hq.1 hv.1)]
      with c c1 c2 c3
    have c4 : (c.through S).trace ⊆ closure half := (trace_sub c S).trans c2
    refine ⟨c.through S, ⟨c4, (N27_4.start_through_eq c S).trans c3, c1⟩, ?_⟩
    show _ = (mapK D.chart c).through (edge' I)
    rw [mapK_of c4, mapK_of c2]
    exact (N7_4Fin.map_through c2 hcc hS fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩).symm
  filter_upwards [ae_of_ae_map hg h1] with B hb
  obtain ⟨c, ⟨c1, c2, a, c3⟩, e⟩ := hb
  rw [mapK_of c1] at e
  have h2 := N79_1Rul.stop_spec hD c1 c2 ∅
  rw [through_none] at h2
  rw [← e]
  exact ⟨h2.1, h2.2, a, by rw [map_back hD c1]; exact c3⟩

end IGBlueprint.Lib.N78_Myc
