import IGBlueprint.Lib.N78_MybSem
import IGBlueprint.Lib.N78_Mug

/-!
# Node 78.1: the data of the correction as an event on codes, for either path held

The lemmas of `N78_MugCod` and `N78_Mug` (first path held) for a flag `s`. `CodB`: the data `Cod` read with codes of the log map, of the disk angle, of the
held line and of the base points. `codB_iff`: this is the same. `codB_meas`: it is an event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg
open QuantumZipper (H)
open IGBlueprint.E3 (flowMean HeldPath canonLeave edgeHeights cellCorr cellDomain)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk Rd Lgp bt_meas ln_lin ln_fam)
open IGBlueprint.Lib.N78_Mug (canon_far pce Hit ept Mid mid_meas lpt lpt_eq lpt_meas at_pt sub_meas Etr etr_meas Oe xpl pcb tight_meas)

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {p : PairParameters} {s : Bool} {I : AnnularCut} {A B : Curve} {D : Chamber} {x : ℂ} {f : Maps} {Ω : Type} [MeasurableSpace Ω]

theorem hit_iff (hf : Cht I A s f) {z : Sph} : Hit f z ↔ z ∈ closure (ch f).U := by
  have h1 : ext f '' closure half = closure (ch f).U := N78_2Mark.chart_image hf.2
  unfold Hit
  rw [← h1, not_forall]
  constructor
  · rintro ⟨q, h⟩
    refine ⟨q.1, q.2, (ext_eq f q.2).trans ?_⟩
    by_contra hn; exact h (dist_pos.2 hn)
  · rintro ⟨q, hq, e⟩
    exact ⟨⟨q, hq⟩, fun h => dist_pos.1 h ((ext_eq f hq).symm.trans e)⟩

theorem heights_form (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (hD : D ∈ I.disks A s) (h : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ c d : ℝ, c < d ∧ edgeHeights I D = Icc c d := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := N78_Mpq.exists_fr I hI (N78_Mub.sep_of hI o) A B s o
  obtain ⟨P, -⟩ := R.pocket D hD h
  refine ⟨h₀, h₁, R.lt, ?_⟩
  ext y
  refine ⟨fun h => ?_, fun hy => IGBlueprint.Piece.far_mem_closure P hm R.lt (R.pb.bank hm) (R.pc.bank hm) ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
  have := P.heights ((I.modulus : ℂ) + (y : ℂ) * Complex.I) (by simp) h
  simpa using this

theorem mid_iff (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) (hf : Cht I A s f) (h : f o1 ∈ I.oneEdge) :
    canonLeave I (ch f) = ch f ↔ ∃ h, Mid I.modulus f h := by
  have hd : ¬ Disjoint (closure (ch f).U) I.oneEdge := fun k => (off_iff hI o hf.1).1 k h
  obtain ⟨c, d, hcd, e⟩ := heights_form hI o hf.1 (not_disjoint_iff_nonempty_inter.1 hd)
  have key : ∀ y : ℝ, Hit f (ept I.modulus y) ↔ y ∈ Icc c d := fun y => by rw [hit_iff hf, ← e]; rfl
  have e1 : canonLeave I (ch f) = ch f ↔ f o1 = ept I.modulus ((c + d) / 2) := by
    rw [canon_far hd, e, csInf_Icc hcd.le, csSup_Icc hcd.le]
    exact ⟨fun k => (congrArg Chamber.leave k).symm, fun k => by unfold ch; rw [k]; rfl⟩
  rw [e1]
  constructor
  · intro k
    refine ⟨(c, d), ⟨(key c).2 ⟨le_rfl, hcd.le⟩, (key d).2 ⟨hcd.le, le_rfl⟩⟩, fun r hr hn => ?_, k⟩
    have := (key r).1 hn
    rcases hr with hr | hr
    · exact absurd this.1 (not_le.2 hr)
    · exact absurd this.2 (not_le.2 hr)
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3, h4⟩
    have h1 := (key a).1 h1
    have h2 := (key b).1 h2
    have ea : a = c := by
      refine le_antisymm (not_lt.1 fun k => ?_) h1.1
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn k
      exact h3 r (Or.inl r2) ((key r).2 ⟨r1.le, r2.le.trans h1.2⟩)
    have eb : b = d := by
      refine le_antisymm h2.2 (not_lt.1 fun k => ?_)
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn k
      exact h3 r (Or.inr r1) ((key r).2 ⟨h2.1.trans r1.le, r2.le⟩)
    rw [← ea, ← eb]; exact h4

theorem etr_iff (hf : Cht I A s f) : (B.openTrace ∩ (ch f).U).Nonempty ↔ Etr f B := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    have ho : IsOpen (Ioo (0 : ℝ) 1 ∩ B.run ⁻¹' (ch f).U) := isOpen_Ioo.inter (hf.2.1.1.1.2.1.1.preimage (N17_2Window.continuous_run B))
    obtain ⟨r, h1⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨t, ht, h⟩
    exact ⟨r, h1.1, inH_iff.2 h1.2⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨_, ⟨t, h1, rfl⟩, inH_iff.1 h2⟩

/-- The codes of the data: the chart with the places of the base points, the word with its places, the ends of the edge, the piece, the point. -/
abbrev Dat := ((Maps × (Side → ℝ)) × (Word × (ℕ → ℝ))) × ((ℝ × ℝ) × (Curve × ℂ))

/-- `Cod` and the value, on codes. -/
def CodB (p : PairParameters) (s : Bool) (I : AnnularCut) (A B : Curve) (x : ℂ) (y : ℝ) (L : Lgp) (E : Edg) (β : Pth) (b : ℝ × ℝ) (c : Dat) : Prop :=
  let m := I.modulus
  let f := c.1.1.1
  let t := c.1.1.2
  let w := c.1.2.1
  let d := c.2.2.1
  let ζ := c.2.2.2
  (Chb m (bk s I A b.1 b.2).1 (bk s I A b.1 b.2).2 (g1 s β) (g2 s β) f ∧ Fre f) ∧ Ptc s I b.1 b.2 f t ∧
    ((¬ Oe m f ∧ w = wd p s I (f o0) t) ∨ (Oe m f ∧ (Trc p s I E c.1.2.2 f (wd p s I (f o0) t) w ∧ TightWord w) ∧ Mid m f c.2.1)) ∧
    (d.trace ⊆ closure half ∧ d.map (ext f) = pcb m f B) ∧
    (ζ ∈ H ∧ lpt L m (value (ext f (pt ζ))) = pt x) ∧ Etr f B ∧ flowMean p.q w d ζ - xpl p.q w ζ = y

theorem codB_iff (hp : p.good) (hI : I.marked) (o : I.ordered (if s then (A, B) else (B, A))) {L : Lgp} (hL : Rd I L) {E : Edg} (hE : Rdg I E) {β : Pth} (hβ : Lk β A) {b : ℝ × ℝ}
    (hb : s = false → Bas I β b.1 b.2) (y : ℝ) : (∃ c, CodB p s I A B x y L E β b c) ↔
      (∃ D ∈ I.disks A s, x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty) ∧ cellCorr p I A s B x = y := by
  have hA : HeldPath I A s := ⟨B, o⟩
  have hc : ∀ f, Cht I A s f ↔ Chb I.modulus (bk s I A b.1 b.2).1 (bk s I A b.1 b.2).2 (g1 s β) (g2 s β) f := fun f =>
    chb_iff (s := s) (pieces_code hI hβ hA hb) (ln_lin _ _) (ln_lin _ _) (gap_code (I := I) hβ s) f
  have hpt : ∀ f t, Pts I A s (f o0) (ext f) t ↔ Ptc s I b.1 b.2 f t := fun f t => ptc_iff hI hβ hA hb f t
  have hpcb : ∀ f, pcb I.modulus f B = pce I f B := fun f => by
    unfold pcb pce
    by_cases k : f o1 ∈ I.oneEdge
    · rw [ite_eq_left k, ite_eq_left (show Oe I.modulus f from edge_mem.1 k)]
    · rw [ite_eq_right k, ite_eq_right (show ¬ Oe I.modulus f from fun k' => k (edge_mem.2 k'))]
  have hm := hI.2.2.2.1
  have hstr : ∀ {f : Maps} {ζ : ℂ}, Cht I A s f → ζ ∈ H → lpt L I.modulus (value (ext f (pt ζ))) = I.logPoint (value (ext f (pt ζ))) := fun {f ζ} hf hζ => by
    have h1 : ext f (pt ζ) ∈ (ch f).U := ⟨pt ζ, N17_2Chart.mem_half.2 hζ, rfl⟩
    obtain ⟨v, hv, e⟩ := N79_1RulMov.disk_sub hf.1 h1
    refine lpt_eq hL hm ?_
    rw [← e]; exact hv
  have hval : ∀ {w : Word} {ζ : ℂ}, ζ ∈ H → xpl p.q w ζ = w.mean p.q ζ := fun {w ζ} hζ => (N78_Kme.mean_eq p.q w hζ).symm
  constructor
  · rintro ⟨⟨⟨⟨f, t⟩, w, xs⟩, h, d, ζ⟩, ⟨h1, h2⟩, h0, h3, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩
    have hf := (hc f).2 h1
    have hC : Cod p s I A B x f t w d ζ := by
      refine ⟨hf, ?_, (hpt f t).2 h0, ?_, h4, h5.trans (hpcb f), h6, (hstr hf h6).symm.trans h7, (etr_iff hf).2 h8⟩
      · rcases h3 with ⟨a, -⟩ | ⟨a, -, b⟩
        · have : Disjoint (closure (ch f).U) I.oneEdge := (off_iff hI o hf.1).2 fun k => a (edge_mem.1 k)
          unfold canonLeave; exact ite_eq_left this
        · exact (mid_iff hI o hf (edge_mem.2 a)).2 ⟨_, b⟩
      · rcases h3 with ⟨a, b⟩ | ⟨a, ⟨b, b'⟩, -⟩
        · exact Or.inl ⟨fun k => a (edge_mem.1 k), b⟩
        · exact Or.inr ⟨edge_mem.2 a, (trm_iff hI hE (fre_ne h2)).2 ⟨xs, b⟩, b'⟩
    refine ⟨hC.entered, ?_⟩
    rw [cod_eval hp hI o hC, ← h9, hval h6]
  · rintro ⟨h, hy⟩
    obtain ⟨f, t, w, d, ζ, hC⟩ := cod_ex hp hI o h
    have hf := hC.cht
    have hfre : Fre f := fun q => dist_pos.2 fun e => far_pole hI o hf.1 (by
      rw [← e, ← ext_eq f q.2, ← N78_2Mark.chart_image hf.2]; exact ⟨q.1, q.2, rfl⟩)
    have hw : ∃ xs h, (¬ Oe I.modulus f ∧ w = wd p s I (f o0) t) ∨ (Oe I.modulus f ∧ (Trc p s I E xs f (wd p s I (f o0) t) w ∧ TightWord w) ∧ Mid I.modulus f h) := by
      rcases hC.wrd with ⟨a, b⟩ | ⟨a, b, c⟩
      · exact ⟨fun _ => 0, 0, Or.inl ⟨fun k => a (edge_mem.2 k), b⟩⟩
      · obtain ⟨xs, b⟩ := (trm_iff hI hE (fre_ne hfre)).1 b
        obtain ⟨h, hh⟩ := (mid_iff hI o hf a).1 hC.can
        exact ⟨xs, h, Or.inr ⟨edge_mem.1 a, ⟨b, c⟩, hh⟩⟩
    obtain ⟨xs, h, hw⟩ := hw
    refine ⟨(((f, t), w, xs), h, d, ζ), ⟨(hc f).1 hf, hfre⟩, (hpt f t).1 hC.pts, hw, ⟨hC.tr, hC.crv.trans (hpcb f).symm⟩, ⟨hC.pos, (hstr hf hC.pos).trans hC.pnt⟩, (etr_iff hf).1 hC.ent, ?_⟩
    rw [hval hC.pos, ← hy, cod_eval hp hI o hC]

theorem codB_meas (hp : p.good) {I : Ω → AnnularCut} (hI : Measurable I) {A B : Ω → Curve} (hA : Measurable A) (hB : Measurable B) {x : Ω → ℂ} (hx : Measurable x)
    {y : Ω → ℝ} (hy : Measurable y) {L : Ω → Lgp} (hL : Measurable L) {E : Ω → Edg} (hE : Measurable E) {β : Ω → Pth} (hβ : Measurable β) {b : Ω → ℝ × ℝ} (hb : Measurable b) {c : Ω → Dat}
    (hc : Measurable c) : Measurable fun ω => CodB p s (I ω) (A ω) (B ω) (x ω) (y ω) (L ω) (E ω) (β ω) (b ω) (c ω) := by
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hf : Measurable fun ω => (c ω).1.1.1 := hc.fst.fst.fst
  have ht : Measurable fun ω => (c ω).1.1.2 := hc.fst.fst.snd
  have hw : Measurable fun ω => (c ω).1.2.1 := hc.fst.snd.fst
  have hd : Measurable fun ω => (c ω).2.2.1 := hc.snd.snd.fst
  have hz : Measurable fun ω => (c ω).2.2.2 := hc.snd.snd.snd
  have hk := bk_meas s hI hA hb.fst hb.snd
  have hv : Measurable fun ω => wd p s (I ω) ((c ω).1.1.1 o0) (c ω).1.1.2 := wd_meas p s hI (at_m hf o0) ht
  have hoe : MeasurableSet {ω | Oe (I ω).modulus (c ω).1.1.1} := edge_meas hm (at_m hf o1)
  have a1 := P (chb_meas (γ := fun ω => g1 s (β ω)) (γ' := fun ω => g2 s (β ω)) hm hk.fst hk.snd (ln_fam hβ _) (ln_fam hβ _) hf)
  have a2 := P (fre_meas hf)
  have i1 : StandardBorelSpace Word := inferInstance
  have a3 := P (measurableSet_eq_fun hw hv)
  have a4 := P (trc_meas p s hI hE hc.fst.snd.snd hf hv hw)
  have a5 := P (tight_meas hw)
  have a6 := mid_meas hm hf hc.snd.fst
  have a7 := P (sub_meas hd)
  have hpc : Measurable fun ω => pcb (I ω).modulus (c ω).1.1.1 (B ω) := Measurable.ite hoe (past_meas hB (at_m hf o0)) (bt_meas hB (at_m hf o0) (at_m hf o1))
  have a8 := P (measurableSet_eq_fun (post_meas hf hd) hpc)
  have a9 := P (hz (N1_1.isOpen_H.measurableSet))
  have a10 := P (measurableSet_eq_fun (lpt_meas hL hm (value_meas.comp (at_pt hf hz))) (Piece.GACross.continuous_pt.measurable.comp hx))
  have a11 := etr_meas hf hB
  have hfl : Measurable fun ω => flowMean p.q (c ω).1.2.1 (c ω).2.2.1 (c ω).2.2.2 := (N78_Kme.flowMeas p.q hp.1.1 hp.1.2).comp (hw.prodMk (hd.prodMk hz))
  have hxp : Measurable fun ω => xpl p.q (c ω).1.2.1 (c ω).2.2.2 := N78_Kme.meas_expl p.q hw
    (fun i => ((N42_1WordReads.measurable_getD .left i).comp hw).fst) (fun i => ((N42_1WordReads.measurable_getD .right i).comp hw).fst) hz
  have a12 := P (measurableSet_eq_fun (hfl.sub hxp) hy)
  exact (a1.and a2).and ((ptc_meas s hI hb.fst hb.snd hf ht).and ((((P hoe).not.and a3).or ((P hoe).and ((a4.and a5).and a6))).and ((a7.and a8).and ((a9.and a10).and (a11.and a12)))))

end IGBlueprint.Lib.N78_Myb
