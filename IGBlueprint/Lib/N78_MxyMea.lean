import IGBlueprint.Lib.N78_MxyTxt
import IGBlueprint.Lib.N78_MctGlu
import IGBlueprint.Lib.N78_Mct
import IGBlueprint.Lib.N78_CcdFinRd
import IGBlueprint.Lib.N78_SlnFinGeo
import IGBlueprint.Lib.N53_2FinExp
import IGBlueprint.Lib.StrongMarkovRestart

/-!
# Node 78.1, `ReadStep`: measurability

* `look_cont`: `look l` is continuous on the closed half plane.
* `edge_meas`: the edge of a measurable observation is `EdgeMeas`.
* `arrives_ana`: `Arrives` is a projection of a Borel relation.
* `after_aemeas`, `rest_aemeas`: the rest of a curve after a stop is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mct (SetRec setRec_trace)
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem half_compact : IsCompact (closure half) := isClosed_closure.isCompact

theorem pole_mem : pole ∈ closure half := N17_2Chart.pole_mem

theorem look_cont {a : Passage} (ha : a.line) {l : Lens} (hl : l.incident a (a.translate 1)) : ContinuousOn (look l) (closure half) := by
  have h1 : ContinuousOn (fun y => expPacked (l.chart y)) (closure half) :=
    N53_2Fin.exp_cont.comp hl.1.2.2.1 fun y hy =>
      N78_SlnFin.closure_room_Pts ha (N77_5Second.line_translate ha 1) hl (hl.1.2.2.2.1.mapsTo hy)
  exact h1.congr fun z hz => ite_eq_left hz

theorem look_meas {l : Lens} (hl : ContinuousOn (look l) (closure half)) : Measurable (look l) := by
  have hb : BorelSpace Sph := ⟨rfl⟩
  have h : look l = (closure half).piecewise (look l) fun _ => pole := by
    funext z
    by_cases hz : z ∈ closure half
    · rw [piecewise_eq_of_mem _ _ _ hz]
    · rw [piecewise_eq_of_notMem _ _ _ hz]; exact ite_eq_right hz
  rw [h]
  exact ContinuousOn.measurable_piecewise hl continuousOn_const isClosed_closure.measurableSet

/-! ### The edge -/

section Edge
variable {K : Type} [MeasurableSpace K]

theorem paths_meas : Measurable fun o : OuterObservation => o.paths := by
  have h : Measurable fun o : OuterObservation => (o.paths, o.receiverEnds, o.jumps, o.offsets, o.seeds, o.spots) := comap_measurable _
  exact h.fst

theorem edge_rec {l : Lens} (hl : ContinuousOn (look l) (closure half)) {O : K → OuterObservation} (hO : Measurable O) :
    SetRec fun k => edgeOf l (O k) := by
  have hS : SetRec fun k => (O k).paths.1.trace ∪ (O k).paths.2.trace :=
    (setRec_trace.comp (measurable_fst.comp (paths_meas.comp hO))).union (setRec_trace.comp (measurable_snd.comp (paths_meas.comp hO)))
  have e : ∀ k, edgeOf l (O k) = {pole} ∪ closure half ∩ look l ⁻¹' ((O k).paths.1.trace ∪ (O k).paths.2.trace) := by
    intro k; ext z
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · rw [mem_singleton_iff] at h; exact ⟨h ▸ pole_mem, Or.inl h⟩
      · exact ⟨h1, Or.inr h2⟩
  have hR : SetRec fun k => closure half ∩ look l ⁻¹' ((O k).paths.1.trace ∪ (O k).paths.2.trace) := by
    refine ⟨fun k => hl.preimage_isClosed_of_isClosed isClosed_closure (hS.1 k), fun B hB => ?_⟩
    have hC : IsClosed (look l '' (closure half ∩ B)) :=
      ((half_compact.inter_right hB).image_of_continuousOn (hl.mono inter_subset_left)).isClosed
    convert hS.2 _ hC using 1
    ext k
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, h3⟩; exact ⟨look l z, h2, z, ⟨h1, h3⟩, rfl⟩
    · rintro ⟨-, h2, z, ⟨h1, h3⟩, rfl⟩; exact ⟨z, ⟨h1, h2⟩, h3⟩
  rw [show (fun k => edgeOf l (O k)) = fun k => {pole} ∪ closure half ∩ look l ⁻¹' ((O k).paths.1.trace ∪ (O k).paths.2.trace) from funext e]
  exact (N78_Mct.setRec_const isClosed_singleton).union hR

theorem edge_graph {l : Lens} (hl : ContinuousOn (look l) (closure half)) {O : K → OuterObservation} (hO : Measurable O) :
    MeasurableSet {z : K × Sph | z.2 ∈ edgeOf l (O z.1)} := by
  have hp : Measurable fun k => (O k).paths := paths_meas.comp hO
  have hk : Measurable fun z : K × Sph => look l z.2 := (look_meas hl).comp measurable_snd
  have h1 : MeasurableSet {z : K × Sph | look l z.2 ∈ (O z.1).paths.1.trace} :=
    (hk.prodMk (hp.fst.comp measurable_fst)) N43_4Fin.measurableSet_mem_trace
  have h2 : MeasurableSet {z : K × Sph | look l z.2 ∈ (O z.1).paths.2.trace} :=
    (hk.prodMk (hp.snd.comp measurable_fst)) N43_4Fin.measurableSet_mem_trace
  have h3 : MeasurableSet {z : K × Sph | z.2 ∈ closure half} := measurable_snd (isClosed_closure (s := half)).measurableSet
  have h4 : MeasurableSet {z : K × Sph | z.2 = pole} := measurable_snd (measurableSet_singleton pole)
  have e : {z : K × Sph | z.2 ∈ edgeOf l (O z.1)} = {z | z.2 ∈ closure half} ∩ ({z | z.2 = pole} ∪
      ({z | look l z.2 ∈ (O z.1).paths.1.trace} ∪ {z | look l z.2 ∈ (O z.1).paths.2.trace})) := rfl
  rw [e]
  exact h3.inter (h4.union (h1.union h2))

end Edge

theorem edge_meas {l : Lens} (hl : ContinuousOn (look l) (closure half)) {O : Three → OuterObservation} (hO : Measurable O) :
    EdgeMeas fun k => edgeOf l (O k) := by
  have h1 := edge_rec hl hO
  have h2 := edge_graph hl hO
  have h3 := N78_Mct.measurable_stop h1
  unfold EdgeMeas
  exact ⟨h1.1, h2, h3⟩

/-! ### The rest of a curve -/

theorem after_aemeas (μ : Measure (Curve × Curve)) [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q.1.start ≠ q.1.finish) :
    AEMeasurable (fun q : Curve × Curve => q.1.after q.2) μ := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  let R : (Curve × Curve) × Curve → Prop := fun w => ∃ t : ℝ, (w.1.1.start ≠ w.1.1.finish ∧ t ∈ unitInterval) ∧
    w.1.1.part 0 t = w.1.2 ∧ w.1.1.part t 1 = w.2
  have hR : Ana R := by
    refine Ana.ex (P := fun w : ((Curve × Curve) × Curve) × ℝ => (w.1.1.1.start ≠ w.1.1.1.finish ∧ w.2 ∈ unitInterval) ∧
      w.1.1.1.part 0 w.2 = w.1.1.2 ∧ w.1.1.1.part w.2 1 = w.1.2) (.of_meas (measurableSet_setOfPred.1 ?_))
    have c1 : Measurable fun w : ((Curve × Curve) × Curve) × ℝ => w.1.1.1 := measurable_fst.fst.fst
    have p1 : Measurable fun w : ((Curve × Curve) × Curve) × ℝ => w.1.1.1.part 0 w.2 :=
      CurveMeas.measurable_part.comp (c1.prodMk (measurable_const.prodMk measurable_snd))
    have p2 : Measurable fun w : ((Curve × Curve) × Curve) × ℝ => w.1.1.1.part w.2 1 :=
      CurveMeas.measurable_part.comp (c1.prodMk (measurable_snd.prodMk measurable_const))
    exact ((measurableSet_eq_fun ((N1_1.measurable_run 0).comp c1) ((N1_1.measurable_run 1).comp c1)).compl.inter
      (measurable_snd measurableSet_Icc)).inter
      ((measurableSet_eq_fun p1 measurable_fst.fst.snd).inter (measurableSet_eq_fun p2 measurable_fst.snd))
  have key : ∀ q z, R (q, z) → q.1.after q.2 = z := by
    rintro ⟨c, d⟩ z ⟨t, ⟨h1, h2⟩, h3, h4⟩
    show c.after d = z
    rw [← show c.part 0 t = d from h3, StrongMarkov.after_part (N1_1.Lc_pos_of_ne h1) h2]; exact h4
  let T : Curve × Curve → Curve := fun q => if ∃ z, R (q, z) then q.1.after q.2 else (Classical.epsilon fun _ : Curve => False)
  have hT : AEMeasurable T μ := hR.graph (z₀ := Classical.epsilon fun _ : Curve => False)
    (fun q z h => (ite_eq_left ⟨z, h⟩).trans (key q z h)) (fun q h => ite_eq_right h) μ
  refine hT.congr ?_
  filter_upwards [hμ] with q hq
  by_cases h : ∃ z, R (q, z)
  · exact ite_eq_left h
  · refine (ite_eq_right h).trans ?_
    show _ = Classical.epsilon fun c => ∃ t ∈ unitInterval, q.1.part 0 t = q.2 ∧ q.1.part t 1 = c
    congr 1
    funext c
    exact propext ⟨False.elim, fun ⟨t, h1, h2, h3⟩ => h ⟨c, t, ⟨hq, h1⟩, h2, h3⟩⟩

theorem rest_aemeas {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → Curve} (hX : AEMeasurable X ν)
    (hn : ∀ᵐ ω ∂ν, (X ω).start ≠ (X ω).finish) {S : Stop} (hS : S.good) : AEMeasurable (fun ω => S.rest (X ω)) ν := by
  match S, hS with
  | none, _ => exact hX
  | some S, hS =>
    have h1 : AEMeasurable (fun ω => (X ω, S.cut (X ω))) ν := hX.prodMk (hS.1.2.1.comp_aemeasurable hX)
    have hm : MeasurableSet {q : Curve × Curve | q.1.start ≠ q.1.finish} :=
      (measurableSet_eq_fun ((N1_1.measurable_run 0).comp measurable_fst) ((N1_1.measurable_run 1).comp measurable_fst)).compl
    have h2 : ∀ᵐ q ∂ν.map fun ω => (X ω, S.cut (X ω)), q.1.start ≠ q.1.finish := (ae_map_iff h1 hm).2 hn
    have h3 := (after_aemeas _ h2).comp_aemeasurable h1
    exact h3

end IGBlueprint.Lib.N78_Mxy
