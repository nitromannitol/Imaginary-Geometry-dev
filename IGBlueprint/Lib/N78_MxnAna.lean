import IGBlueprint.Lib.N78_MhgAna
import IGBlueprint.Lib.N78_MhgFwd
import IGBlueprint.Lib.N78_MtoFin

/-!
# Node 78.1, `cx_term`: the graph of the draw in the terminal chamber

`Draw`: the entry of a terminal chamber of the held line and the law of the flow line of a terminal word in it, up to the outer edge. `draw_iff`: on codes.
`draw_ana`: this graph is a projection of a Borel set. `draw_unique`, `draw_start`: one value, and the lines start at the entry.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N61_1 (wdil)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk lk_ex lk_meas ln_lin)
open IGBlueprint.Lib.N78_Mhg

namespace IGBlueprint.Lib.N78_Mxn

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The entry `z` of a terminal chamber and the law `F` drawn in it. -/
def Draw (p : PairParameters) (s : Bool) (I : AnnularCut) (A : Curve) (z : Sph) (F : Measure Curve) : Prop :=
  ∃ D ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty ∧ z = D.enter ∧ ∃ v : Word, I.terminalWord p s A D v ∧
    F = (inChart D.chart (chordal p.q v)).map (fun B => B.through I.oneEdge)

/-- The Borel clauses on the code of the held line, the edge and the base points, and of the terminal chamber with its word. -/
def Db (p : PairParameters) (s : Bool) (I : AnnularCut) (A : Curve) (b : Bc) (l : Lc) : Prop :=
  Lk b.1.1 A ∧ (s = false → Bas I b.1.1 b.2.1 b.2.2) ∧
    (Chb I.modulus (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 (g1 s b.1.1) (g2 s b.1.1) l.1.1 ∧ (l.1.1 o1 ≠ pole ∧ (value (l.1.1 o1)).re = I.modulus)) ∧
    Fre l.1.1 ∧ Ptc s I b.2.1 b.2.2 l.1.1 l.1.2 ∧ Trc p s I b.1.2 l.2.2 l.1.1 (wd p s I (l.1.1 o0) l.1.2) l.2.1

variable {p : PairParameters} {s : Bool} {I : AnnularCut} {A : Curve} {z : Sph} {F : Measure Curve}

/-- **The draw on codes.** -/
theorem draw_iff (hp : p.good) (hI : I.marked) (o : HeldPath I A s) : Draw p s I A z F ↔
    ∃ c : Bc × Lc, Rdg I c.1.1.2 ∧ Db p s I A c.1 c.2 ∧ z = c.2.1.1 o0 ∧ F = Lw p.q I.modulus c.2.1.1 c.2.2.1 := by
  have hq : 0 < p.q := hp.1.1
  have hh := o
  obtain ⟨A', o⟩ := o
  constructor
  · rintro ⟨D, hD, hE, hz, w, hw, hF⟩
    obtain ⟨β, hβ⟩ : ∃ β, Lk β A := by
      have hnp := Root782.ordered_no_pole _ _ o
      cases s
      · exact lk_ex (o.1 true).1 hnp.2
      · exact lk_ex (o.1 false).1 hnp.1
    obtain ⟨E, hE'⟩ := rdg_ex hI
    obtain ⟨f, y, f1, f2, f3, f4, f5, f6⟩ := code_dom (p := p) hI o hD
    have hbas : s = false → Bas I β (I.nearestBase A .right) (I.nearestBase A .left) := fun hs => by
      subst hs
      exact (bas_iff hI.2.2.2.2.2.2.1 hβ (o.1 true).2.1).2 ⟨rfl, rfl⟩
    have hpc := pieces_code hI hβ hh hbas
    have hT := trm_of f2 hw
    rw [f6] at hT
    obtain ⟨x, hx⟩ := (trm_iff hI hE' (fre_ne f5)).1 hT
    have hlv : f o1 ∈ I.oneEdge := by
      rw [show f o1 = D.leave from congrArg Chamber.leave f1]
      by_contra h
      exact not_disjoint_iff_nonempty_inter.2 hE ((off_iff hI o hD).2 h)
    refine ⟨(((β, E), (I.nearestBase A .right, I.nearestBase A .left)), ((f, y), (w, x))), hE', ⟨hβ, hbas,
      ⟨(chb_iff hpc (ln_lin _ _) (ln_lin _ _) (gap_code hβ s) f).1 f3, edge_mem.1 hlv⟩, f5, (ptc_iff hI hβ hh hbas f y).1 f4, hx⟩, ?_, ?_⟩
    · exact hz.trans (congrArg Chamber.enter f1).symm
    · rw [hF, law_same hq hw.1.1 f2, lw_eq f5 hw.1.1]
  · rintro ⟨⟨b, l⟩, hE, ⟨hβ, hbas, ⟨k1, k2⟩, k3, k4, k5⟩, hz, hF⟩
    dsimp only at hE hβ hbas k1 k2 k3 k4 k5 hz hF
    have hpc := pieces_code hI hβ hh hbas
    have hC : Cht I A s l.1.1 := (chb_iff hpc (ln_lin _ _) (ln_lin _ _) (gap_code hβ s) _).2 k1
    have hd : ch l.1.1 ∈ I.disks A s := hC.1
    obtain ⟨a, ha, he⟩ := exists_dil hd.2.1 (far_pole hI o hd) hC.2
    have hT := (trm_iff hI hE (fre_ne k3)).2 ⟨_, k5⟩
    have hv : I.word p s A (ch l.1.1) = wdil a (wd p s I (l.1.1 o0) l.1.2) := word_of hd.2.1 ha he ((ptc_iff hI hβ hh hbas _ _).2 k4)
    refine ⟨ch l.1.1, hd, ⟨(ch l.1.1).leave, (N79_1Rul.Nea.ends_closure hd.2.1).2, edge_mem.2 k2⟩, hz, wdil a l.2.1, term_of ha he hv hT, ?_⟩
    rw [hF, law_dil hq hT.1.1 hd.2.1 ha he, lw_eq k3 hT.1.1]

section Meas

variable {Ω : Type} [MeasurableSpace Ω]

theorem db_meas (p : PairParameters) (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A) {b : Ω → Bc} (hb : Measurable b)
    {l : Ω → Lc} (hl : Measurable l) : Measurable fun ω => Db p s (I ω) (A ω) (b ω) (l ω) := by
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hf : Measurable fun ω => (l ω).1.1 := hl.fst.fst
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  exact (P (lk_meas hb.fst.fst hA)).and ((Measurable.imp measurable_const (P (bas_meas hI hb.fst.fst hb.snd.fst hb.snd.snd))).and
    (((P (chb_m hI hA hb s hf)).and (P (edge_meas hm (at_m hf o1)))).and ((P (fre_meas hf)).and ((ptc_meas s hI hb.snd.fst hb.snd.snd hf hl.fst.snd).and
      (P (trc_meas p s hI hb.fst.snd hl.snd.snd hf (wd_meas p s hI (at_m hf o0) hl.fst.snd) hl.snd.fst))))))

end Meas

/-- **The graph of the draw is a projection of a Borel set.** -/
theorem draw_ana (hp : p.good) (s : Bool) : Ana fun z : (AnnularCut × Curve) × (Sph × ProbabilityMeasure Curve) =>
    (z.1.1.marked ∧ HeldPath z.1.1 z.1.2 s) ∧ Draw p s z.1.1 z.1.2 z.2.1 (z.2.2 : Measure Curve) := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have j1 : StandardBorelSpace Edg := edg_std
  have j2 : StandardBorelSpace (Side → ℝ) := by
    have : Countable Side := Function.Injective.countable (β := Bool) (f := fun s => match s with | .left => false | .right => true)
      fun a b h => by cases a <;> cases b <;> simp_all
    infer_instance
  have hM : Ana fun I : AnnularCut => I.marked := N78_CcdFin.marked_ana IGBlueprint.Piece.rayAnalytic
  have j4 : StandardBorelSpace Bc := inferInstance
  have j5 : StandardBorelSpace Lc := inferInstance
  let W := ((AnnularCut × Curve) × (Sph × ProbabilityMeasure Curve)) × (Bc × Lc)
  have hI : Measurable fun w : W => w.1.1.1 := measurable_fst.fst.fst
  have hA : Measurable fun w : W => w.1.1.2 := measurable_fst.fst.snd
  have hz : Measurable fun w : W => w.1.2.1 := measurable_fst.snd.fst
  have hν : Measurable fun w : W => (w.1.2.2 : Measure Curve) := measurable_subtype_coe.comp measurable_fst.snd.snd
  have hb : Measurable fun w : W => w.2.1 := measurable_snd.fst
  have hl : Measurable fun w : W => w.2.2 := measurable_snd.snd
  have hL : Measurable fun w : W => Lw p.q w.1.1.1.modulus w.2.2.1.1 w.2.2.2.1 := lw_meas hp.1.1 (Piece.measurable_gs.comp hI) hl.fst.fst hl.snd.fst
  have pr : ∀ w : W, IsProbabilityMeasure (Lw p.q w.1.1.1.modulus w.2.2.1.1 w.2.2.2.1) := fun w => lw_prob hp.1.1 _ _ _
  have pr' : ∀ w : W, IsProbabilityMeasure (w.1.2.2 : Measure Curve) := fun w => inferInstance
  have h1 := (rdg_ana hM).comp (f := fun w : W => (w.1.1.1, w.2.1.1.2)) (hI.prodMk hb.fst.snd)
  have h2 := (held_ana s).comp (f := fun w : W => w.1.1) measurable_fst.fst
  have h3 := Ana.of_meas (db_meas p s hI hA hb hl)
  have h4 := Ana.of_meas (measurableSet_setOfPred.1 (measurableSet_eq_fun hz (at_m hl.fst.fst o0)))
  have h5 := Ana.of_meas (measurableSet_setOfPred.1 (eq_meas hν hL))
  refine ((h1.and h2).and (h3.and (h4.and h5))).ex.congr fun z => ?_
  constructor
  · rintro ⟨c, ⟨⟨a, b⟩, -, o⟩, d, e, g⟩
    exact ⟨⟨a, o⟩, (draw_iff hp a o).2 ⟨c, b, d, e, g⟩⟩
  · rintro ⟨⟨a, o⟩, h⟩
    obtain ⟨c, b, d, e, g⟩ := (draw_iff hp a o).1 h
    exact ⟨c, ⟨⟨a, b⟩, a.2.2.2.1, o⟩, d, e, g⟩

/-- The law of a draw is a probability on lines from the entry. -/
theorem draw_start (hp : p.good) (hI : I.marked) (o : HeldPath I A s) (h : Draw p s I A z F) : IsProbabilityMeasure F ∧ ∀ᵐ b ∂F, b.start = z := by
  obtain ⟨⟨b, l⟩, -, -, hz, hF⟩ := (draw_iff hp hI o).1 h
  dsimp only at hz hF
  have hq : 0 < p.q := hp.1.1
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  refine ⟨hF ▸ lw_prob hq _ _ _, ?_⟩
  rw [hF, hz]
  unfold Lw
  refine (ae_map_iff (thr_meas measurable_const (post_meas measurable_const measurable_id)).aemeasurable
    (N4_3Start.continuous_start.measurable (measurableSet_singleton _))).2 ?_
  filter_upwards [N4_3Start.ae_start hq (ow_ord l.2.1) (PathMeasurable.aemeasurable_path hq (ow_ord l.2.1))] with c hc
  have e1 : (thr I.modulus (c.map (ext l.1.1))).start = (c.map (ext l.1.1)).start := by
    unfold thr
    exact N1_1J.part_start _ _ _
  show (thr I.modulus (c.map (ext l.1.1))).start = l.1.1 o0
  rw [e1, ← ext_eq l.1.1 (N17_2Chart.pt_zero_mem)]
  exact (PassesProof.start_map c (ext_cont l.1.1)).trans (congrArg (ext l.1.1) (hc.trans (congrArg pt Complex.ofReal_zero)))

/-- One draw for each held line, from the change of the target. -/
theorem draw_unique (hp : p.good) (hI : I.marked) (o : HeldPath I A s) {z' : Sph} {F' : Measure Curve} (h : Draw p s I A z F) (h' : Draw p s I A z' F') :
    z = z' ∧ F = F' := by
  obtain ⟨D, hD, hE, hz, w, hw, hF⟩ := h
  obtain ⟨D', hD', hE', hz', w', hw', hF'⟩ := h'
  obtain ⟨B, o'⟩ := id o
  exact ⟨by rw [hz, hz', (N78_Mto.last_same hI o' hD hD' hE hE').2], by rw [hF, hF']; exact E3.terminal_law p hp I hI A s o D D' hD hD' hE hE' w w' hw hw'⟩

end IGBlueprint.Lib.N78_Mxn
