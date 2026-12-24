import IGBlueprint.Lib.N78_MugCod
import IGBlueprint.Lib.N78_MucAsm

/-!
# Node 78.1: the correction has an analytic graph

`corrAna`: where a chamber of the first path is entered by the second path, the graph of `cellCorr` is a projection of a Borel set (`CorrAna p`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Mug

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg
open QuantumZipper (H)
open IGBlueprint.E3 (flowMean HeldPath canonLeave cellCorr)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le run_meas)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk lk_ex Rd rd_ex Ze ze_ex read_ana Lgp lgp_std lgp_ev bt_meas lk_meas ln_lin ln_fam)

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {x : ℂ} {Ω : Type} [MeasurableSpace Ω]

/-- The codes of the data: the chart, the word with its places, the ends of the edge, the piece, the point. -/
abbrev Dat := (Maps × (Word × (ℕ → ℝ))) × ((ℝ × ℝ) × (Curve × ℂ))

/-- `f o1` is on the outer edge. -/
def Oe (m : ℝ) (f : Maps) : Prop := f o1 ≠ pole ∧ (value (f o1)).re = m

/-- The mean of a word, written out. -/
def xpl (q : ℝ) (w : Word) (z : ℂ) : ℝ :=
  N78_Kme.expl q w (fun i => ((w.atSide .left).getD i (0, 0)).1) (fun i => ((w.atSide .right).getD i (0, 0)).1) z

/-- The piece of the moving path, on codes. -/
def pcb (m : ℝ) (f : Maps) (B : Curve) : Curve := if Oe m f then B.after (B.through {f o0}) else B.between (f o0) (f o1)

/-- `Cod` and the value, on codes. -/
def CodB (p : PairParameters) (I : AnnularCut) (A B : Curve) (x : ℂ) (y : ℝ) (L : Lgp) (E : Edg) (β : Pth) (c : Dat) : Prop :=
  let m := I.modulus
  let f := c.1.1
  let w := c.1.2.1
  let d := c.2.2.1
  let ζ := c.2.2.2
  (Chb m (bk true I A 0 0).1 (bk true I A 0 0).2 (g1 true β) (g2 true β) f ∧ Fre f) ∧
    ((¬ Oe m f ∧ w = p.word) ∨ (Oe m f ∧ (Trc p true I E c.1.2.2 f p.word w ∧ TightWord w) ∧ Mid m f c.2.1)) ∧
    (d.trace ⊆ closure half ∧ d.map (ext f) = pcb m f B) ∧
    (ζ ∈ H ∧ lpt L m (value (ext f (pt ζ))) = pt x) ∧ Etr f B ∧ flowMean p.q w d ζ - xpl p.q w ζ = y

theorem codB_iff (hp : p.good) (hI : I.marked) (o : I.ordered (A, B)) {L : Lgp} (hL : Rd I L) {E : Edg} (hE : Rdg I E) {β : Pth} (hβ : Lk β A) (y : ℝ) :
    (∃ c, CodB p I A B x y L E β c) ↔ N78_Muc.Entered I (A, B) x ∧ cellCorr p I A true B x = y := by
  have o' : I.ordered (if true then (A, B) else (B, A)) := o
  have hA : HeldPath I A true := ⟨B, o⟩
  have hc : ∀ f, Cht I A true f ↔ Chb I.modulus (bk true I A 0 0).1 (bk true I A 0 0).2 (g1 true β) (g2 true β) f := fun f =>
    chb_iff (s := true) (pieces_code (u := 0) (v := 0) hI hβ hA fun h => by cases h) (ln_lin _ _) (ln_lin _ _) (gap_code (I := I) hβ true) f
  have hpcb : ∀ f, pcb I.modulus f B = pce I f B := fun f => by
    unfold pcb pce
    by_cases k : f o1 ∈ I.oneEdge
    · rw [ite_eq_left k, ite_eq_left (show Oe I.modulus f from edge_mem.1 k)]
    · rw [ite_eq_right k, ite_eq_right (show ¬ Oe I.modulus f from fun k' => k (edge_mem.2 k'))]
  have hm := hI.2.2.2.1
  have hstr : ∀ {f : Maps} {ζ : ℂ}, Cht I A true f → ζ ∈ H → lpt L I.modulus (value (ext f (pt ζ))) = I.logPoint (value (ext f (pt ζ))) := fun {f ζ} hf hζ => by
    have h1 : ext f (pt ζ) ∈ (ch f).U := ⟨pt ζ, N17_2Chart.mem_half.2 hζ, rfl⟩
    obtain ⟨v, hv, e⟩ := N79_1RulMov.disk_sub hf.1 h1
    refine lpt_eq hL hm ?_
    rw [← e]; exact hv
  have hval : ∀ {w : Word} {ζ : ℂ}, ζ ∈ H → xpl p.q w ζ = w.mean p.q ζ := fun {w ζ} hζ => (N78_Kme.mean_eq p.q w hζ).symm
  constructor
  · rintro ⟨⟨⟨f, w, xs⟩, h, d, ζ⟩, ⟨h1, h2⟩, h3, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩
    have hf := (hc f).2 h1
    have hC : Cod p I A B x f w d ζ := by
      refine ⟨hf, ?_, ?_, h4, h5.trans (hpcb f), h6, (hstr hf h6).symm.trans h7, (etr_iff hf).2 h8⟩
      · rcases h3 with ⟨a, -⟩ | ⟨a, -, b⟩
        · have : Disjoint (closure (ch f).U) I.oneEdge := (off_iff hI o' hf.1).2 fun k => a (edge_mem.1 k)
          unfold canonLeave; exact ite_eq_left this
        · exact (mid_iff hI o hf (edge_mem.2 a)).2 ⟨_, b⟩
      · rcases h3 with ⟨a, b⟩ | ⟨a, ⟨b, b'⟩, -⟩
        · exact Or.inl ⟨fun k => a (edge_mem.1 k), b⟩
        · exact Or.inr ⟨edge_mem.2 a, (trm_iff hI hE (fre_ne h2)).2 ⟨xs, b⟩, b'⟩
    refine ⟨hC.entered, ?_⟩
    rw [cod_eval hp hI o hC, ← h9, hval h6]
  · rintro ⟨h, hy⟩
    obtain ⟨f, w, d, ζ, hC⟩ := cod_ex hp hI o h
    have hf := hC.cht
    have hfre : Fre f := fun q => dist_pos.2 fun e => far_pole hI o' hf.1 (by
      rw [← e, ← ext_eq f q.2, ← N78_2Mark.chart_image hf.2]; exact ⟨q.1, q.2, rfl⟩)
    have hw : ∃ xs h, (¬ Oe I.modulus f ∧ w = p.word) ∨ (Oe I.modulus f ∧ (Trc p true I E xs f p.word w ∧ TightWord w) ∧ Mid I.modulus f h) := by
      rcases hC.wrd with ⟨a, b⟩ | ⟨a, b, c⟩
      · exact ⟨fun _ => 0, 0, Or.inl ⟨fun k => a (edge_mem.2 k), b⟩⟩
      · obtain ⟨xs, b⟩ := (trm_iff hI hE (fre_ne hfre)).1 b
        obtain ⟨h, hh⟩ := (mid_iff hI o hf a).1 hC.can
        exact ⟨xs, h, Or.inr ⟨edge_mem.1 a, ⟨b, c⟩, hh⟩⟩
    obtain ⟨xs, h, hw⟩ := hw
    refine ⟨((f, w, xs), h, d, ζ), ⟨(hc f).1 hf, hfre⟩, hw, ⟨hC.tr, hC.crv.trans (hpcb f).symm⟩, ⟨hC.pos, (hstr hf hC.pos).trans hC.pnt⟩, (etr_iff hf).1 hC.ent, ?_⟩
    rw [hval hC.pos, ← hy, cod_eval hp hI o hC]

theorem codB_meas (hp : p.good) {I : Ω → AnnularCut} (hI : Measurable I) {A B : Ω → Curve} (hA : Measurable A) (hB : Measurable B) {x : Ω → ℂ} (hx : Measurable x)
    {y : Ω → ℝ} (hy : Measurable y) {L : Ω → Lgp} (hL : Measurable L) {E : Ω → Edg} (hE : Measurable E) {β : Ω → Pth} (hβ : Measurable β) {c : Ω → Dat}
    (hc : Measurable c) : Measurable fun ω => CodB p (I ω) (A ω) (B ω) (x ω) (y ω) (L ω) (E ω) (β ω) (c ω) := by
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hf : Measurable fun ω => (c ω).1.1 := hc.fst.fst
  have hw : Measurable fun ω => (c ω).1.2.1 := hc.fst.snd.fst
  have hd : Measurable fun ω => (c ω).2.2.1 := hc.snd.snd.fst
  have hz : Measurable fun ω => (c ω).2.2.2 := hc.snd.snd.snd
  have hb := bk_meas true hI hA (u := fun _ => 0) measurable_const (v := fun _ => 0) measurable_const
  have hoe : MeasurableSet {ω | Oe (I ω).modulus (c ω).1.1} := edge_meas hm (at_m hf o1)
  have a1 := P (chb_meas hm hb.fst hb.snd (ln_fam hβ 0) (ln_fam hβ 1) hf)
  have a2 := P (fre_meas hf)
  have i1 : StandardBorelSpace Word := inferInstance
  have a3 := P (measurableSet_eq_fun hw (measurable_const (a := p.word)))
  have a4 := P (trc_meas p true hI hE hc.fst.snd.snd hf (v := fun _ => p.word) measurable_const hw)
  have a5 := P (tight_meas hw)
  have a6 := mid_meas hm hf hc.snd.fst
  have a7 := P (sub_meas hd)
  have hpc : Measurable fun ω => pcb (I ω).modulus (c ω).1.1 (B ω) := Measurable.ite hoe (past_meas hB (at_m hf o0)) (bt_meas hB (at_m hf o0) (at_m hf o1))
  have a8 := P (measurableSet_eq_fun (post_meas hf hd) hpc)
  have a9 := P (hz (N1_1.isOpen_H.measurableSet))
  have a10 := P (measurableSet_eq_fun (lpt_meas hL hm (value_meas.comp (at_pt hf hz))) (Piece.GACross.continuous_pt.measurable.comp hx))
  have a11 := etr_meas hf hB
  have hfl : Measurable fun ω => flowMean p.q (c ω).1.2.1 (c ω).2.2.1 (c ω).2.2.2 := (N78_Kme.flowMeas p.q hp.1.1 hp.1.2).comp (hw.prodMk (hd.prodMk hz))
  have hxp : Measurable fun ω => xpl p.q (c ω).1.2.1 (c ω).2.2.2 := N78_Kme.meas_expl p.q hw
    (fun i => ((N42_1WordReads.measurable_getD .left i).comp hw).fst) (fun i => ((N42_1WordReads.measurable_getD .right i).comp hw).fst) hz
  have a12 := P (measurableSet_eq_fun (hfl.sub hxp) hy)
  exact (a1.and a2).and ((((P hoe).not.and a3).or ((P hoe).and ((a4.and a5).and a6))).and ((a7.and a8).and ((a9.and a10).and (a11.and a12))))

/-- The parameters and the codes. -/
abbrev Prs := ((AnnularCut × DirectedPair) × ℂ) × ℝ
abbrev Cds := (Lgp × IGBlueprint.Piece.PhiC) × ((Edg × Pth) × Dat)

/-- **Where a chamber is entered, the correction has an analytic graph.** -/
theorem corrAna (hp : p.good) : N78_Muc.CorrAna p := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 := lgp_std
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have i7 : StandardBorelSpace Edg := edg_std
  have i8 : StandardBorelSpace Dat := inferInstance
  have hX : Measurable fun w : Prs × Cds => w.1.1.1.2 := measurable_fst.fst.fst.snd
  have hX1 : Measurable fun w : Prs × Cds => w.1.1.1.2.1 := measurable_fst.comp hX
  have hX2 : Measurable fun w : Prs × Cds => w.1.1.1.2.2 := measurable_snd.comp hX
  have h1 : Ana fun w : Prs × Cds => w.1.1.1.1.marked ∧ Rd w.1.1.1.1 w.2.1.1 ∧ Ze w.1.1.1.1 w.2.1.2 :=
    (read_ana N78_Muc.marked_an).comp (f := fun w : Prs × Cds => (w.1.1.1.1, w.2.1.1, w.2.1.2)) (by fun_prop)
  have h2 : Ana fun w : Prs × Cds => w.1.1.1.1.marked ∧ Rdg w.1.1.1.1 w.2.2.1.1 :=
    (rdg_ana N78_Muc.marked_an).comp (f := fun w : Prs × Cds => (w.1.1.1.1, w.2.2.1.1)) (by fun_prop)
  have h3 : Ana fun w : Prs × Cds => 0 < w.1.1.1.1.modulus ∧ w.1.1.1.1.ordered (w.1.1.1.2.1, w.1.1.1.2.2) :=
    (ord_ana true).comp (f := fun w : Prs × Cds => ((w.1.1.1.1, w.1.1.1.2.1), w.1.1.1.2.2)) ((measurable_fst.fst.fst.fst.prodMk hX1).prodMk hX2)
  have h4 : Ana fun w : Prs × Cds => (pole ∉ w.1.1.1.2.1.trace ∧ pole ∉ w.1.1.1.2.2.trace) ∧ Lk w.2.2.1.2 w.1.1.1.2.1 :=
    .of_meas (((measurableSet_setOfPred.1 (in_meas hX1 measurable_const)).not.and (measurableSet_setOfPred.1 (in_meas hX2 measurable_const)).not).and
      (measurableSet_setOfPred.1 (lk_meas (by fun_prop) hX1)))
  have h5 : Ana fun w : Prs × Cds => CodB p w.1.1.1.1 w.1.1.1.2.1 w.1.1.1.2.2 w.1.1.2 w.1.2 w.2.1.1 w.2.2.1.1 w.2.2.1.2 w.2.2.2 :=
    .of_meas (codB_meas hp (by fun_prop) hX1 hX2 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  refine ((h1.and h2).and (h3.and (h4.and h5))).ex.congr fun z => ?_
  constructor
  · rintro ⟨⟨⟨L, ζ⟩, ⟨E, β⟩, c⟩, ⟨⟨a1, a2, -⟩, -, a3⟩, ⟨-, a4⟩, ⟨⟨a5, a6⟩, a7⟩, a8⟩
    exact ⟨⟨a1, a4, a5, a6⟩, (codB_iff hp a1 a4 a2 a3 a7 _).1 ⟨c, a8⟩⟩
  · rintro ⟨⟨a1, a4, a5, a6⟩, h⟩
    obtain ⟨L, hL⟩ := rd_ex a1
    obtain ⟨ζ, hz⟩ := ze_ex a1
    obtain ⟨E, hE⟩ := rdg_ex a1
    obtain ⟨β, hβ⟩ := lk_ex (a4.1 false).1 a5
    obtain ⟨c, hc⟩ := (codB_iff hp a1 a4 hL hE hβ _).2 h
    exact ⟨((L, ζ), (E, β), c), ⟨⟨a1, hL, hz⟩, a1, hE⟩, ⟨a1.2.2.2.1, a4⟩, ⟨⟨a5, a6⟩, hβ⟩, hc⟩

end IGBlueprint.Lib.N78_Mug
