import IGBlueprint.Lib.N14_1PocketMatchChart
import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N7_4SideAvoid

/-!
The continuation step for the existence at four of node 14.1: once a proper piece of the
pocket flow line is carried onto a proper piece of the global flow line, the chart carries the
whole pocket line onto the global line (node 7.4).
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- The marks and the readings of the word of a pocket are those of the global word,
transported along the base of the pocket. -/
theorem pocket_reading {w : Word} (hw : w.ordered) {c : Curve} (hc : N4_5I.Good c) {s : Side}
    (hav : Disjoint c.realTrace s.ray) {p : Pocket} (hp : p.ofChord c) (hps : p.side = s) :
    (∀ x ∈ s.ray, p.atReal x ∈ s.ray ∧ p.chart (realPt x) = realPt (p.atReal x)) ∧
    (∀ x ∈ s.ray, x ∉ (pocketWord w p.chart s).marks ↔ p.atReal x ∉ w.marks) ∧
    (∀ x ∈ s.ray, (pocketWord w p.chart s).cum s |x| = w.cum s |p.atReal x|) := by
  obtain ⟨h0, h1, M, hMI, -, hM⟩ := exists_matchChart_pocket hw hc hav hp hps
  have hbase : p.base = s.physicalRay := base_eq hc hav hp hps
  have hmono := N7_4.atReal_realInv_props hp hps hbase h0 h1
  have hat := hmono.1
  have hcj := N6_4.chart_inj hp
  have hf : ∀ x ∈ s.ray, (M.f (p.atReal x)).re = x := by
    intro x hx
    have hz : ((p.atReal x : ℝ) : ℂ) ∈ points M.W ∪ Complex.ofReal '' M.I :=
      Or.inr ⟨p.atReal x, hMI ▸ (hat x hx).1, rfl⟩
    have he : pt (M.f (p.atReal x)) = pt (x : ℂ) := by
      rw [← M.Φ_pt _ hz, (hM _ hz).2]
      have e : (pt ((p.atReal x : ℝ) : ℂ)) = p.chart (realPt x) := (hat x hx).2.symm
      rw [e]
      exact N6_4.inverseOn_self (N9_8.realPt_mem_closure_half x) hcj
    have h := congrArg value he
    change M.f (p.atReal x) = (x : ℂ) at h
    rw [h, Complex.ofReal_re]
  refine ⟨hat, fun x hx => ⟨fun hxm hym => hxm ?_, fun hym => ?_⟩, fun x hx => ?_⟩
  · have hy := (hat x hx).1
    have hbank : bank p.chart s = s.physicalRay := by rw [← hps] at hbase ⊢; exact hbase
    have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hps ▸ hav)
    have hSC : StripChart p.chart (onSphere p.dom) (pt 0) pole := by
      have := hp.2.2.2.2.1
      rwa [hfl.1, hfl.2, hc.2.1, hc.2.2.1] at this
    have hne0 : p.atReal x ≠ 0 := by
      intro h
      have h' : 0 < s.sign * p.atReal x := hy
      rw [h, mul_zero] at h'
      exact lt_irrefl _ h'
    rcases hym with h | h
    · exact absurd h hne0
    cases s with
    | left =>
      have hneg : p.atReal x < 0 := by
        have h' : 0 < (-1 : ℝ) * p.atReal x := hy
        linarith
      rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
      swap
      · have h2 : 0 ≤ w.xR i := hw.2.2.2 i
        rw [hi] at h2
        linarith
      have hsp := preMark_spec hSC hbank hneg
      have he : preMark p.chart .left (realPt (p.atReal x)) = x :=
        hmono.2.1.injOn
          (show preMark p.chart .left (realPt (p.atReal x)) ∈ Side.left.ray by
            have h' := hsp.1
            show 0 < (-1 : ℝ) * _
            linarith) hx hsp.2
      have hlen : (pocketWord w p.chart .left).left.length = w.left.length := by
        simp [pocketWord, rechart_eq]
      have hget : (pocketWord w p.chart .left).xL (Fin.cast hlen.symm i)
          = pm p.chart (w.xL i) := by
        show ((w.rechart p.chart .left)[(i : ℕ)]'_).1 = pm p.chart (w.left[(i : ℕ)]'i.2).1
        simp [Word.rechart, Word.atSide, Side.select, pm]
      have hx' : (pocketWord w p.chart .left).xL (Fin.cast hlen.symm i) = x := by
        rw [hget, hi]
        simp [pm, hne0, he]
      rw [← hx']
      exact mem_marks_left _ _
    | right =>
      have hpos : 0 < p.atReal x := by
        have h' : 0 < (1 : ℝ) * p.atReal x := hy
        linarith
      rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h2 : w.xL i ≤ 0 := hw.2.1 i
        rw [hi] at h2
        linarith
      have hsp := preMarkR_spec hSC hbank hpos
      have he : preMark p.chart .right (realPt (p.atReal x)) = x :=
        hmono.2.1.injOn
          (show preMark p.chart .right (realPt (p.atReal x)) ∈ Side.right.ray by
            have h' := hsp.1
            show 0 < (1 : ℝ) * _
            linarith) hx hsp.2
      have hlen : (pocketWord w p.chart .right).right.length = w.right.length := by
        simp [pocketWord, rechart_eq_right]
      have hget : (pocketWord w p.chart .right).xR (Fin.cast hlen.symm i)
          = pmR p.chart (w.xR i) := by
        show ((w.rechart p.chart .right)[(i : ℕ)]'_).1 = pmR p.chart (w.right[(i : ℕ)]'i.2).1
        simp [Word.rechart, Word.atSide, Side.select, pmR]
      have hx' : (pocketWord w p.chart .right).xR (Fin.cast hlen.symm i) = x := by
        rw [hget, hi]
        simp [pmR, hne0, he]
      rw [← hx']
      exact mem_marks_right _ _
  · have h := M.marks (p.atReal x) (hMI ▸ (hat x hx).1) hym
    rwa [hf x hx] at h
  · have h := M.cum (p.atReal x) (hMI ▸ (hat x hx).1) s (hat x hx).1
    rw [hf x hx] at h
    exact h.symm

/-- **The continuation.** The pocket line and the global line are sampled with the random
locality data of node 7.4; if a proper piece of the pocket line is carried onto a proper piece
of the global line, the chart carries the whole pocket line onto the global line. -/
theorem map_eq_of_launch {k : ℝ} {w₀ : Word} (hw₀ : w₀.ready) {s : Side}
    (hgt : ∀ r : ℝ, 0 ≤ r → -2 < w₀.cum s r)
    {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace s.ray) {p : Pocket}
    (hp : p.ofChord c) (hps : p.side = s) (hv₀ : (pocketWord w₀ p.chart s).ready)
    {a b : Stage} {h : HField}
    {G_int : N4_6ReceiverSample.ReferenceGraphs}
    {G_real : N7_4.SideRealCapIndex w₀ s → N4_6ReceiverSample.ReferenceGraphs}
    {D_poly : ∀ cs : N7_4.GoodPolyIndex w₀ s, ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
      N6_4.IntDiskCharts N6_4.stdCap (N7_4.polyBankA w₀ cs.1) i}
    {R_poly : ∀ cs : N7_4.GoodPolyIndex w₀ s, ∀ i : N6_4.IntChartIndex N6_4.stdCap,
      N6_4.IntReceiverCharts N6_4.stdCap (N7_4.polyBankA w₀ cs.1) w₀ i (D_poly cs i.1)}
    {D_real : ∀ qr : N7_4.SideRealCapIndex w₀ s, ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
      N4_6ReceiverCharts.DiskCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) i}
    {R_real : ∀ qr : N7_4.SideRealCapIndex w₀ s, ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
      N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap (N6_4.bankA w₀ qr.1.1 qr.1.2) w₀ i (D_real qr i.1)}
    {D_polyB : ∀ (cs : N7_4.GoodPolyIndex w₀ s),
      (N7_4.polyBankB (pocketWord w₀ p.chart s) p cs.1).good N6_4.stdCap
        (N7_4.polyBankVal w₀ s cs.1) s →
      ∀ i : N6_4.IntDiskIndex N6_4.stdCap,
        N6_4.IntDiskCharts N6_4.stdCap (N7_4.polyBankB (pocketWord w₀ p.chart s) p cs.1) i}
    {R_polyB : ∀ (cs : N7_4.GoodPolyIndex w₀ s)
      (hg : (N7_4.polyBankB (pocketWord w₀ p.chart s) p cs.1).good N6_4.stdCap
        (N7_4.polyBankVal w₀ s cs.1) s),
      ∀ i : N6_4.IntChartIndex N6_4.stdCap,
        N6_4.IntReceiverCharts N6_4.stdCap (N7_4.polyBankB (pocketWord w₀ p.chart s) p cs.1)
          (pocketWord w₀ p.chart s) i (D_polyB cs hg i.1)}
    {D_realB : ∀ (qr : N7_4.SideRealCapIndex w₀ s),
      (N7_4.bankB_inv (pocketWord w₀ p.chart s) p qr.1.1 qr.1.2).good N6_4.stdCap
        (w₀.cum s |(qr.1.1 : ℝ) - qr.1.2|) s →
      ∀ i : N4_6ReceiverIndex.DiskIndex N6_4.stdCap,
        N4_6ReceiverCharts.DiskCharts N6_4.stdCap
          (N7_4.bankB_inv (pocketWord w₀ p.chart s) p qr.1.1 qr.1.2) i}
    {R_realB : ∀ (qr : N7_4.SideRealCapIndex w₀ s)
      (hg : (N7_4.bankB_inv (pocketWord w₀ p.chart s) p qr.1.1 qr.1.2).good N6_4.stdCap
        (w₀.cum s |(qr.1.1 : ℝ) - qr.1.2|) s),
      ∀ i : N4_6ReceiverIndex.ChartIndex N6_4.stdCap,
        N4_6ReceiverCharts.ReceiverCharts N6_4.stdCap
          (N7_4.bankB_inv (pocketWord w₀ p.chart s) p qr.1.1 qr.1.2)
          (pocketWord w₀ p.chart s) i (D_realB qr hg i.1)}
    (hsa : N7_4.FixedPolySamples k w₀ s G_int G_real D_poly R_poly D_real R_real a h)
    (hsb : N7_4.PocketPolySamples k w₀ (pocketWord w₀ p.chart s) s p G_int G_real
      D_polyB R_polyB D_realB R_realB b (p.inPocket k h))
    (ha : halfChord a.path) (hb : halfChord b.path)
    (hamk : ∀ x ∈ s.ray, x ∈ w₀.marks → x ∉ a.path.realTrace)
    (hbopp : Disjoint b.path.realTrace s.opp.ray)
    (hstart : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
      (b.path.part 0 t₀).map p.chart = a.path.part 0 s₀) :
    b.path.map p.chart = a.path := by
  have hread := pocket_reading hw₀.1 hc hav hp hps
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hps ▸ hav)
  have hcs : halfChord c := by
    refine ⟨?_, ?_, ?_⟩
    · rw [N7_4.curve_start_eq_run_zero]; exact hc.2.1
    · rw [N7_4.curve_finish_eq_run_one]; exact hc.2.2.1
    · exact hc.2.2.2.1
  have has : a.path.Simple := by
    obtain ⟨B, hp_a, hfr_a⟩ := hsa.2.2.2.2.2.1
    exact N7_4.stage_path_simple_of_sle hw₀ hfr_a hsa.1 hsa.2.2.2.1 hsa.2.2.2.2.1 hp_a
  have hbs : b.path.Simple := by
    obtain ⟨B, hp_b, hfr_b⟩ := hsb.2.2.2.2.2.1
    exact N7_4.stage_path_simple_of_sle hv₀ hfr_b hsb.1 hsb.2.2.2.1 hsb.2.2.2.2.1 hp_b
  have htr_a : a.path.trace ⊆ closure half := N7_4.stage_path_trace_sub_closure_half hsa.1
  have htr_b : b.path.trace ⊆ closure half := N7_4.stage_path_trace_sub_closure_half hsb.1
  have hpi : InjOn p.chart (closure half) := N6_4.chart_inj hp
  have hchart1 : p.chart pole = pole :=
    (show p.chart pole = c.run p.last from hp.2.2.2.2.1.1.2.2).trans
      ((congrArg c.run hfl.2).trans hc.2.2.1)
  rcases N7_4.pocket_prefix_continue (sd := s) hw₀ hv₀ hc.1 hcs hav hp hps
      (base_eq hc hav hp hps) hread.2.1 hread.2.2
      (fun t _ z _ _ => hgt _ (abs_nonneg z))
      hsa hsb has hbs htr_a htr_b (N7_4.stage_path_start_eq_zero hsa.1)
      (N7_4.stage_path_start_eq_zero hsb.1)
      (fun t _ u hu heq x hxm hxs hrun => by
        have hy := hread.1 x hxs
        have hym : p.atReal x ∈ w₀.marks := by
          by_contra hn
          exact (hread.2.1 x hxs).2 hn hxm
        refine hamk _ hy.1 hym (show realPt (p.atReal x) ∈ a.path.trace from ?_)
        refine ⟨u, Ioo_subset_Icc_self hu, ?_⟩
        rw [← heq, hrun, hy.2])
      hstart with h1 | h2 | h3 | h4
  · exact h1
  · obtain ⟨t, ht, u, -, -, ⟨x, hx, hxe⟩, -⟩ := h2
    exact absurd hx (Set.disjoint_left.1 hbopp
      (show realPt x ∈ b.path.trace from ⟨t, Ioo_subset_Icc_self ht, hxe.symm⟩))
  · obtain ⟨u, hu, -, hfin⟩ := h3
    have hbf : b.path.finish = pole := hb.2.1
    rw [hbf, hchart1] at hfin
    have haf : a.path.run 1 = pole := by
      rw [← N7_4.curve_finish_eq_run_one]; exact ha.2.1
    exact absurd (has (Ioo_subset_Icc_self hu) unitInterval.one_mem (hfin.symm.trans haf.symm))
      hu.2.ne
  · obtain ⟨t, ht, -, hfin⟩ := h4
    have haf : a.path.finish = pole := ha.2.1
    rw [haf, ← hchart1] at hfin
    have hbt : b.path.run t ∈ closure half := htr_b ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    have hpl : (pole : Sph) ∈ closure half := by
      have h := N7_4.stage_path_trace_sub_closure_half hsb.1
      refine h ⟨1, unitInterval.one_mem, ?_⟩
      rw [← N7_4.curve_finish_eq_run_one]; exact hb.2.1
    have he : b.path.run t = pole := hpi hbt hpl hfin
    have hb1 : b.path.run 1 = pole := by
      rw [← N7_4.curve_finish_eq_run_one]; exact hb.2.1
    exact absurd (hbs (Ioo_subset_Icc_self ht) unitInterval.one_mem (he.trans hb1.symm)) ht.2.ne

end IGBlueprint.Lib.N14_1
