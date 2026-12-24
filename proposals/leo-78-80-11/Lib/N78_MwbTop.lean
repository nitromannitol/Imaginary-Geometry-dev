import IGBlueprint.Lib.N78_MwbBnk
import IGBlueprint.Lib.N78_MwbWal
import IGBlueprint.Lib.N6_3MeetEvent

/-!
# Node 78.1: `ChordStep`

In each complete chamber the chordal line of the word of the rule is a good piece almost surely. The last chamber is marked again at the landing point
`X.finish` of the given partner; there the chordal line of a terminal word up to the edge is a good rest almost surely (`chordStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok (GoodPiece GoodRest full)
open IGBlueprint.Lib.N17_2Layout (mapK measurable_mapK mapK_of)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {I : AnnularCut} {A X : Curve} {s : Bool} {D : Chamber}

/-- What is known almost surely of the chord in the half-plane. -/
structure Half (I : AnnularCut) (s : Bool) (D : Chamber) (w : Word) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  sub : c.trace ⊆ closure half
  walls : ∀ K ∈ walls I s D, ∀ q ∈ closure half, D.chart q ∈ K → q ∉ c.trace
  finish : c.finish ≠ pole → ∃ (σ : Side) (r : ℝ), 0 ≤ r ∧ c.finish = realPt (σ.sign * r) ∧ w.cum σ r ≤ -2

theorem half_ae (hp : p.good) (hI : I.marked) (o : I.ordered (if s then (A, X) else (X, A))) (hD : D ∈ I.disks A s) {w : Word}
    (hw : OffEdge p I A s D w) : ∀ᵐ c ∂chordal p.q w, Half I s D w c := by
  have hq := hp.1.1
  have hr := hw.1
  filter_upwards [N5_2.ae_chordal_simple_ready hp.1 hr, N4_3Start.ae_start hq hr.1 (PathMeasurable.aemeasurable_path hq hr.1), N3_2.ae_trace hq hr.1,
    wall_ae hp hI o hD hw, N8_3Fin.ae_finish ⟨hq, hp.1.2.le⟩ hr] with c c1 c2 c3 c4 c5
  refine ⟨c1, c2.trans (congrArg pt Complex.ofReal_zero), c3, c4, fun h => ?_⟩
  obtain ⟨z, hz, hb⟩ := c5 h
  obtain ⟨σ, r, h1, h2, h3⟩ := N79_1RulMov.bad_cum hr.1 hb
  exact ⟨σ, r, h1, hz.trans h2, h3⟩

/-- The image in the chamber. -/
theorem Half.clean {w : Word} {c : Curve} (hD : D.marked) (h : Half I s D w c) : Clean I s D (c.map D.chart) ∧ (c.map D.chart).finish = D.chart c.finish := by
  have hcc := N79_1Rul.chart_cont hD
  obtain ⟨m1, m2, m3⟩ := N7_4Fin.map_facts' (hcc.mono h.sub)
  refine ⟨⟨N6_4Fin.simple_map_on h.simple h.sub hcc (N79_1Rul.chart_inj hD), ?_, ?_, fun K hK => ?_⟩, m2⟩
  · show (Curve.map _ _).run 0 = _
    rw [m1, show Curve.run _ 0 = pt 0 from h.start, N79_1Rul.chart_zero hD]
  · exact m3.subset.trans ((image_mono h.sub).trans (N79_1Rul.chart_image hD))
  · rw [m3, Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ h1
    exact h.walls K hK q (h.sub hq) h1 hq

theorem inChart_mapK {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (f : SphereMap) : inChart f (chordal k w) = (chordal k w).map (mapK f) :=
  Measure.map_congr ((N3_2.ae_trace hk hw).mono fun _ hc => (mapK_of hc).symm)

/-- **A complete chamber.** -/
theorem complete_ae (hp : p.good) (hI : I.marked) (o : I.ordered (if s then (A, X) else (X, A))) (hD : D ∈ full I A s) :
    ∀ᵐ c ∂inChart D.chart (chordal p.q (I.word p s A D)), GoodPiece I s D c := by
  have hdm : D.marked := hD.1.2.1
  have hr := word_ready hp hI o hD.1
  rw [inChart_mapK hp.1.1 hr.1]
  have hm : MeasurableSet {c : Curve | Clean I s D c ∧ c.finish ∈ ({D.leave} : Set Sph)} := meas_clean.inter (meas_finish isClosed_singleton)
  have h1 : ∀ᵐ c ∂(chordal p.q (I.word p s A D)).map (mapK D.chart), Clean I s D c ∧ c.finish ∈ ({D.leave} : Set Sph) := by
    refine (ae_map_iff (measurable_mapK (N79_1Rul.chart_cont hdm)).aemeasurable hm).2 ?_
    filter_upwards [half_ae hp hI o hD.1 (w := I.word p s A D) ⟨hr, fun _ _ _ _ => rfl⟩] with c hc
    rw [mapK_of hc.sub]
    obtain ⟨h2, h3⟩ := hc.clean hdm
    refine ⟨h2, h3.trans ?_⟩
    have h4 : c.finish = pole := by
      by_contra h
      obtain ⟨σ, r, h5, -, h6⟩ := hc.finish h
      exact absurd h6 (not_le.2 (N79_1RulMov.cum_word hp σ h5))
    rw [h4]; exact (N79_1Rul.chart_strip hdm).1.2.2
  exact h1.mono fun c hc => piece_of hdm hD.2 hc.1 hc.2

/-- **The last chamber**, with the exit at the landing point of the partner. -/
theorem last_ae (hp : p.good) (hI : I.marked) (hm : I.outer.matched p) (cr : I.crossing (if s then (A, X) else (X, A))) (hD : D ∈ I.disks A s)
    (hen : D.enter ∉ I.oneEdge) (hL : D.leave = X.finish) (hLe : D.leave ∈ I.oneEdge) {w : Word} (hw : I.terminalWord p s A D w) :
    ∀ᵐ r ∂(inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge), GoodRest I A s D r := by
  have hdm : D.marked := hD.2.1
  have hpole := N78_Mhg.far_pole hI cr.1 hD
  have hr := hw.1
  set E := N79_1Rul.edge' I with hE
  have hEc : IsClosed E := N79_1Rul.isClosed_edge' I
  rw [N79_1Rul.last_law hdm hpole hp.1.1 hr.1]
  have hms : MeasurableSet {r : Curve | Clean I s D r ∧ r.finish ∈ E ∧ r.firstTime E = 1 ∧ r.finish ∉ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace} := by
    refine meas_clean.inter ((meas_finish hEc).inter (MeasurableSet.inter ?_ ?_))
    · exact (N37_3.measurable_firstTime hEc) (measurableSet_singleton 1)
    · exact (meas_finish ((N79_1Rul.isClosed_trace _).union (N79_1Rul.isClosed_trace _))).compl
  have h1 : ∀ᵐ r ∂(chordal p.q w).map fun c => (mapK D.chart c).through E,
      Clean I s D r ∧ r.finish ∈ E ∧ r.firstTime E = 1 ∧ r.finish ∉ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace := by
    have hmm := (N79_1Rul.measurable_edge I).comp (measurable_mapK (N79_1Rul.chart_cont hdm))
    refine (ae_map_iff hmm.aemeasurable hms).2 ?_
    filter_upwards [half_ae hp hI cr.1 hD ⟨hr, hw.2.1⟩, corner_miss hp hI hm cr hD hen hL hw] with c hc hco
    simp only [Function.comp_apply]
    rw [mapK_of hc.sub, ← hE]
    obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := hc.clean hdm
    set B := c.map D.chart with hB
    -- the image reaches the edge
    have hfin : B.finish ∈ E := by
      refine Or.inr ?_
      rw [b5]
      by_cases h : c.finish = pole
      · rw [h, (N79_1Rul.chart_strip hdm).1.2.2]; exact hLe
      · obtain ⟨σ, r, h5, h6, h7⟩ := hc.finish h
        by_contra h8
        rw [h6] at h8
        rw [hw.2.1 σ r h5 h8] at h7
        exact absurd h7 (not_le.2 (N79_1RulMov.cum_word hp σ h5))
    set τ := B.firstTime E with hτ
    have hτI : τ ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem B E
    have hrun : B.run τ ∈ E := by
      rcases hτI.2.lt_or_eq with h | h
      · exact (N6_3MeetEvent.run_firstTime_mem hEc h).2
      · rw [h]; exact hfin
    have hentE : D.enter ∉ E := fun h => h.elim (fun h => hpole (h ▸ b2 ▸ b3 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)) hen
    have hτ0 : 0 < τ := lt_of_le_of_ne hτI.1 fun h => hentE (by rw [← b2]; show B.run 0 ∈ E; rw [h]; exact hrun)
    have hthr : ∀ u ∈ Icc (0 : ℝ) 1, (B.through E).run u = B.run (τ * u) := fun u hu => N78_Mvk.run_through B E hu
    have hsub : (B.through E).trace ⊆ B.trace := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hthr u hu]; exact ⟨_, unitInterval.mul_mem hτI hu, rfl⟩
    have hrf : (B.through E).finish = B.run τ := (hthr 1 ⟨zero_le_one, le_rfl⟩).trans (by rw [mul_one])
    refine ⟨⟨N78_Mvk.through_simple b1 hτ0, ?_, hsub.trans b3, fun K hK => (b4 K hK).mono_left hsub⟩, by rw [hrf]; exact hrun, ?_, ?_⟩
    · show (B.through E).run 0 = _
      rw [hthr 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact b2
    · refine IGBlueprint.Piece.ft_eq_one fun u hu h => ?_
      rw [hthr u ⟨hu.1, hu.2.le⟩] at h
      have h2 := N15_3G1Cut.firstTime_le (c := B) (A := E) (unitInterval.mul_mem hτI ⟨hu.1, hu.2.le⟩) h
      have h3 : τ * u < τ := by nlinarith [hu.2]
      exact absurd h2 (not_le.2 h3)
    · rw [hrf]
      have h2 : B.run τ ∈ B.trace := ⟨τ, hτI, rfl⟩
      have h3 : B.run τ ∈ I.oneEdge := hrun.resolve_left fun h => hpole (h ▸ b3 h2)
      rw [N61_3Fin.map_trace ((N79_1Rul.chart_cont hdm).mono hc.sub)] at h2
      obtain ⟨q, hq, hq'⟩ := h2
      rw [← hq'] at h3 ⊢
      exact fun h => hco q (hc.sub hq) h3 h hq
  exact h1.mono fun r hr => rest_of hdm hpole hLe hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

/-- **`ChordStep`.** -/
theorem chordStep : N78_Mok.ChordStep := by
  intro p hp I hI hs hm A X s cr hlast
  refine ⟨fun D hD => ⟨(word_ready hp hI cr.1 hD.1).1, complete_ae hp hI cr.1 hD⟩, ?_⟩
  obtain ⟨D, hD, hne⟩ := hlast
  obtain ⟨f, hf⟩ := IGBlueprint.Piece.remarked IGBlueprint.Piece.lastInside I hI hs A X s cr D hD hne
  have hXe : X.finish ∈ I.oneEdge := by cases s <;> [exact cr.2.1.1; exact cr.2.2.1]
  have hD' : (⟨D.U, D.enter, X.finish⟩ : Chamber) ∈ I.disks A s := ⟨hD.1, ⟨f, hf⟩, hD.2.2.1, hD.2.2.2.1, Or.inl hXe⟩
  obtain ⟨w, hw⟩ := IGBlueprint.Piece.termWord I p hp hI hs hm A X s cr D hD hne hD'
  exact ⟨_, hD', hne, w, hw, last_ae hp hI hm cr hD' (IGBlueprint.Piece.passesPart I hI hs A X s cr.1 D hD hne).2 rfl hXe hw⟩

end IGBlueprint.Lib.N78_Mwb
