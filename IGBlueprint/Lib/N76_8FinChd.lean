import IGBlueprint.Lib.N76_8FinDefs
import IGBlueprint.Lib.N1_3M3

/-!
# Node 76.8: the reversed chord between the reversed walls

`crl_bare`: from eight on the reversed critical chord is the unweighted chord (19.3). `log_chord`: the reversed chord of a lens is the chord of the
turned lens along the reversed path. `Gap`: one gap between two lines, with its lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc Adm Diam pk pk_mem pk_mem_Adm pk_injective mem_range_of_notMem lineArc_range arc_mem_Adm Below)
open IGBlueprint.Lib.N48_4Fin (Str Chd exch_closure)
open IGBlueprint.Lib.N74_3Fin (crl fr tl crl_prob crl_half fr_half meas_fr map_E map_exch flip01 fr_fun chart_tl)
open IGBlueprint.Lib.N77_2Fin (E nS ng)

variable {K : ℝ} {a c a' c' : Passage} {l l' : Lens}

/-! ### The law -/

/-- The unweighted chord. -/
abbrev bar (K : ℝ) : Measure Curve := chordal K .bare

theorem crit_compl (K : ℝ) : (criticalPair K).complement K = .adjacent 0 0 := by
  have h : ∀ x : ℝ, (∑ i : Fin 1, (([((0:ℝ),x)] : Marks).get i).2) = x := fun x => by simp
  unfold criticalPair Word.complement Word.complementSide
  have h1 : (Word.adjacent (crit K) (crit K)).total .left = crit K := h _
  have h2 : (Word.adjacent (crit K) (crit K)).total .right = crit K := h _
  rw [h1,h2,sub_self]
  simp [Word.atSide,Side.select,Word.adjacent]

theorem adj_bare (hK : 0 < K) : chordal K (.adjacent 0 0) = bar K := by
  have h1 : IsStageLaw K (.adjacent 0 0) (stageLaw K (.adjacent 0 0)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK (N3_2.ordered_adj _ _))
  refine (N1_3.hasLawOn_bare hK (fun i => ?_) (fun i => ?_) h1).2
  · fin_cases i; rfl
  · fin_cases i; rfl

/-- **The reversed critical chord is the unweighted one**, from eight on. -/
theorem crl_bare (hK : 8 ≤ K) : (crl K).map E = bar K := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  have hc0 : 0 ≤ crit K := by unfold crit; linarith
  have hfl : (criticalPair K).filling K := ⟨N7_1.legal_adj hc hc,fun s r hr => by
    unfold criticalPair
    rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl⟩
  have hn : (criticalPair K).nonneg := fun s r hr => by
    unfold criticalPair
    rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact hc0
  have h1 := N19_3Fin.n19_3 K hK _ hfl hn half (pt 0) pole id N17_2Close.stripChart_id
  have h2 : chordIn id K (criticalPair K) = crl K := by
    unfold chordIn inChart
    rw [show (fun c : Curve => c.map id) = id from funext N61_1.map_id_curve,Measure.map_id]
  rw [h2,crit_compl] at h1
  rw [map_E,h1,←adj_bare hK0]
  exact map_exch _

/-- The same in another scale. -/
theorem crl_fr (hK : 8 ≤ K) {r : ℝ} (hr : 0 < r) : (crl K).map (fr r) = bar K := by
  have h1 : (crl K).map (fr r) = ((crl K).map E).map fun c => c.map (dilation r) :=
    (Measure.map_map (N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')) N77_2Fin.meas_E).symm
  rw [h1,crl_bare hK,←adj_bare (by linarith)]
  exact N77_2Fin.adj_scale (by linarith) _ _ hr

theorem bar_prob (hK : 0 < K) : IsProbabilityMeasure (bar K) := by
  rw [←adj_bare hK]; exact StageLaw.isProbabilityMeasure_chordal hK (N3_2.ordered_adj _ _)

theorem bar_half (hK : 0 < K) : ∀ᵐ b ∂bar K, b.trace ⊆ closure half := by
  rw [←adj_bare hK]; exact N3_2.ae_trace hK (N3_2.ordered_adj _ _)

/-! ### The reversed chord -/

/-- The chord of a lens in the logarithmic plane. -/
def lch (l : Lens) (b : Curve) : Curve := b.map (l.chart ∘ exchange)

theorem neg_eq : (atInfinity Neg.neg : SphereMap) = nS := by
  funext x
  induction x using OnePoint.rec <;> rfl

theorem log_packed (ha : ProperLine a.pos) : logReverse a.packedLine = (ng a).packedLine := by
  rw [N77_2Fin.ng_packed ha,logReverse,neg_eq]

theorem lch_cont (hl : l.incident a c) : ContinuousOn (l.chart ∘ exchange) (closure half) :=
  hl.1.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn fun _ hx => exch_closure hx

theorem lch_contOn (hl : l.incident a c) {b : Curve} (hb : b.trace ⊆ closure half) :
    ContinuousOn (fun t => l.chart (exchange (b.run t))) (Icc 0 1) :=
  hl.1.2.2.1.comp (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run b)).continuousOn fun t ht => fr_half hb t ht

/-- **The reversed chord of a lens.** -/
theorem log_chord {r : ℝ} (hr : 0 < r) (H : Str a c) (hl : l.incident a c) {b : Curve} (hb : b.trace ⊆ closure half)
    (hb' : (fr r b).trace ⊆ closure half) : logReverse (lch l b) = lch (tl r l) (fr r b) := by
  have hc := lch_contOn hl hb
  have h1 : ContinuousOn (fun u => l.chart (exchange (b.run (1-u)))) (Icc 0 1) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn fun u hu => flip01 hu
  have hd := N74_3Fin.inc_tl H hl hr
  have hF : ContinuousOn (fun t => dilation r (exchange (b.run (1-t)))) (Icc 0 1) :=
    ((N61_1.continuous_dilation hr.ne').comp (N17_2Rev.continuous_exchange.comp
      ((N17_2Window.continuous_run b).comp (continuous_const.sub continuous_id)))).continuousOn
  obtain ⟨χ,h⟩ := N62_7Fin.exists_clocked hF
  rw [logReverse,neg_eq]
  show ((Curve.ofFun fun t => l.chart (exchange (b.run t))).rev).map nS = _
  rw [N77_2Fin.rev_fun hc,N62_7Fin.map_ofFun h1 (nS.continuous.comp_continuousOn h1)]
  refine N62_7Fin.ofFun_reparam (φ := χ) (lch_contOn hd hb') h.toClk fun u hu => ?_
  have h2 := h.run u hu
  rw [←fr_fun hr] at h2
  show (tl r l).chart (exchange ((fr r b).run (χ u))) = nS _
  rw [h2,chart_tl hr]

/-! ### The gap -/

theorem unpack_packed (z : ℂ) : unpack (packed z) = z := N29_5Fin.unpack_pk z

theorem packed_ends (ha : ProperLine a.pos) : a.packedLine.start = pt (-1) ∧ a.packedLine.finish = pt 1 := by
  have hc := N77_2Fin.arc_cont ha
  rw [N77_2Fin.packed_fun]
  exact ⟨(N4_3Rep.start_ofFun hc).trans (congrArg pt N29_5Fin.lineArc_zero),
    (N37_4Fin.finish_ofFun hc).trans (congrArg pt N29_5Fin.lineArc_one)⟩

/-- One gap between two lines, with its lens. -/
structure Gap (a c : Passage) (l : Lens) : Prop where
  str : Str a c
  la : a.line
  lc : c.line
  apart : range a.pos ∩ range c.pos = ∅
  conn : IsConnected (a.gapRegion c)
  inc : l.incident a c
  scl : l.scaled

theorem Gap.room (G : Gap a c l) : l.room = packed '' a.gapRegion c := by rw [←N46_3Fin.dom_full G.conn G.inc]; rfl

theorem Gap.room_open (G : Gap a c l) : IsOpen l.room := by
  rw [G.room]
  have h1 : IsOpen (a.gapRegion c) := by rw [←N46_3Fin.dom_full G.conn G.inc]; exact l.dom.isOpen
  have h2 := OnePoint.isOpenEmbedding_coe.isOpenMap _ (N29_5Fin.isOpenMap_pk _ h1)
  rwa [image_image] at h2

end IGBlueprint.Lib.N76_8Fin
