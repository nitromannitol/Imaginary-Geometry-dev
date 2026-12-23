import IGBlueprint.Lib.N12_2FinLau

/-!
# Node 12.2: the single active piece near an end

* `piece_set`: the active piece at an end is a closed connected set with the end point and without a real interval;
* `first_wall`: with no active piece of the first pass near the end, the first path is there on the wall;
* `first_piece`: with the active piece in the first pass, the first path is there on this piece;
* `tail_set`, `head_set`: the two ends of the first path, seen from the second pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_9Fin (Sgl sgl_of Jb eB piece_simple)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {r : SideRun} {e : End} {h : HField} {d : ℝ} {i : Leg}

theorem conn_trace (c : Curve) : IsPreconnected c.trace :=
  isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn

/-- The path of a pass. -/
def pth (r : SideRun) (h : HField) (b : Bool) : Curve := if b then (r.all h).2 else (r.all h).1

theorem pth_trace (H : RunOK r e h) (b : Bool) : (pth r h b).trace = r.frame h (b, 0) '' (psg r h b).arc.trace :=
  (H.frame_arc b).symm ▸ by cases b <;> rfl

/-- The points of a path are on its pieces. -/
theorem pth_pieces (H : RunOK r e h) (b : Bool) {m : ℕ} (h0 : ((psg r h b).cursor m).done = false)
    (h1 : ((psg r h b).cursor (m + 1)).done = true) {z : Sph} : z ∈ (pth r h b).trace ↔ ∃ n ≤ m, z ∈ (r.piece h (b, n)).trace := by
  rw [pth_trace H]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, hn, h2⟩ := (arc_pieces (H.ord b) (H.val b) (H.reg b) h0 h1).1 hq
    exact ⟨n, hn, by rw [H.piece_trace (nd_le h0 hn)]; exact ⟨q, h2, rfl⟩⟩
  · rintro ⟨n, hn, hz⟩
    rw [H.piece_trace (nd_le h0 hn)] at hz
    obtain ⟨q, h2, rfl⟩ := hz
    exact ⟨q, (arc_pieces (H.ord b) (H.val b) (H.reg b) h0 h1).2 ⟨n, hn, h2⟩, rfl⟩

/-- **The active piece at an end.** -/
theorem piece_set (H : RunOK r e h) (hg : Sgl r e h i) : IsClosed (r.piece h i).trace ∧ IsPreconnected (r.piece h i).trace ∧
    tip e ∈ (r.piece h i).trace ∧ Thn (r.piece h i).trace ∧ (r.piece h i).trace ⊆ (pth r h i.1).trace := by
  refine ⟨N9_8.isClosed_trace _, conn_trace _, ?_, ?_, ?_⟩
  · obtain ⟨h1, -, h3⟩ := piece_simple H hg
    have h4 : N10_9Fin.tip (eB i.1 e) ∈ Jb i.1 '' (r.piece h i).trace := by
      rw [← h1, ← h3]
      split_ifs
      · exact start_mem _
      · exact finish_mem _
    obtain ⟨q, hq, e1⟩ := h4
    have e2 : q = tip e := by
      have h5 := congrArg (Jb i.1) e1
      rw [N10_9Fin.Jb_Jb] at h5
      rw [h5]
      have e3 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
      have e4 : exchange pole = pt 0 := N6_3.exchange_pole
      generalize i.1 = b
      cases b <;> cases e
      · rfl
      · rfl
      · exact e4
      · exact e3
    exact e2 ▸ hq
  · obtain ⟨b, n⟩ := i
    rw [H.piece_trace hg.run]
    have hT := (st_all (H.ord b) (H.val b) (H.reg b) n hg.run).1.trav
    have hw := (N12_1Fin.piece_walk (H.ord b) (H.val b) (H.reg b) hg.run).1
    refine thn_cht (H.frame_cht b) (image_subset_iff.2 fun q hq => hT.emb.maps (hw.sub hq)) (thn_cht hT.emb.cht hw.sub ?_)
    have hr : ((psg r h b).cursor n).w.ready := hg.rdy
    unfold pieceOf
    rw [ite_eq_left hr]
    exact (H.reg b n hg.run hr).thin
  · obtain ⟨b, n⟩ := i
    obtain ⟨m, m0, m1⟩ := exists_end (H.ord b) (H.val b) (H.reg b)
    refine fun z hz => (pth_pieces H b m0 m1).2 ⟨n, ?_, hz⟩
    by_contra hn
    have h2 := nd_le (m := n) hg.run (show m + 1 ≤ n by omega)
    rw [m1] at h2; exact Bool.noConfusion h2

/-! ### The first path near the end -/

theorem piece_conn (H : RunOK r e h) {b : Bool} {n : ℕ} (h0 : ((psg r h b).cursor n).done = false)
    (hr : ¬ ((psg r h b).cursor n).w.ready) {z : Sph} (hz : z ∈ (r.piece h (b, n)).trace) :
    ∃ q ∈ Rim (psg r h b).side, z = r.frame h (b, 0) q := by
  rw [H.piece_trace h0] at hz
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hz
  have hT := (st_all (H.ord b) (H.val b) (H.reg b) n h0).1.trav
  exact ⟨_, hT.rim ((N9_3Fin.piece_facts (k := (psg r h b).k) (s := (psg r h b).side) fun h => absurd h hr).2.2 hr hq), rfl⟩

/-- **Without active pieces the first path is on the wall.** -/
theorem first_wall (H : RunOK r e h) (hd : ∀ n, r.stochastic h (false, n) → Disjoint (r.piece h (false, n)).trace (e.near d)) :
    (r.all h).1.trace ∩ e.near d ⊆ closure r.s.physicalRay := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨m, m0, m1⟩ := exists_end (H.ord false) (H.val false) (H.reg false)
  obtain ⟨n, hn, h2⟩ := (pth_pieces H false m0 m1).1 hz
  by_cases hr : ((psg r h false).cursor n).w.ready
  · exact absurd hz' (disjoint_left.1 (hd n ⟨(used_iff false m0 m1 n).2 hn, hr⟩) h2)
  · obtain ⟨q, hq, rfl⟩ := piece_conn H (nd_le m0 hn) hr h2
    rw [closure_ray]
    exact H.disk_rim.subset ⟨q, hq, rfl⟩

/-- The end neighbourhoods on the wall, in the chart of the disk. -/
theorem disk_mono (hM : Middle r.M) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (r.disk.chart (bp r.s x) ∉ End.bottom.near d → r.disk.chart (bp r.s y) ∉ End.bottom.near d) ∧
    (r.disk.chart (bp r.s y) ∉ End.top.near d → r.disk.chart (bp r.s x) ∉ End.top.near d) := by
  obtain ⟨T, hT, -⟩ := exists_disk hM r.s
  obtain ⟨a1, a2⟩ := hT.of hx
  obtain ⟨b1, b2⟩ := hT.of (hx.trans hxy)
  have a2 : r.disk.chart (bp r.s x) = realPt (r.s.sign * T.symm x) := a2
  have b2 : r.disk.chart (bp r.s y) = realPt (r.s.sign * T.symm y) := b2
  rw [a2, b2]
  have h1 : T.symm x ≤ T.symm y := T.symm.monotone hxy
  generalize T.symm x = u at *
  generalize T.symm y = v at *
  have hn : ∀ w : ℝ, realPt (r.s.sign * w) = pt 0 ↔ w = 0 := fun w => by
    rw [← realPt_zero]
    exact ⟨fun h => (mul_eq_zero.1 (realPt_inj h)).resolve_left (sign_ne _), fun h => by rw [h, mul_zero]⟩
  have hp : ∀ w : ℝ, realPt (r.s.sign * w) ≠ pole := fun w => OnePoint.coe_ne_infty _
  have hl : ∀ w : ℝ, 0 ≤ w → level (realPt (r.s.sign * w)) = Real.log w := fun w hw => by
    show Real.log ‖((r.s.sign * w : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sgn, abs_of_nonneg hw]
  constructor
  · contrapose!
    intro h
    rcases near_iff.1 h with h2 | ⟨h2, -, h3⟩
    · have : v = 0 := (hn v).1 h2
      rw [show u = 0 by linarith, mul_zero, realPt_zero]; exact tip_near _ _
    · rcases a1.eq_or_lt with h4 | h4
      · rw [← h4, mul_zero, realPt_zero]; exact tip_near _ _
      · refine near_iff.2 (Or.inr ⟨fun h5 => h4.ne' ((hn u).1 h5), hp u, ?_⟩)
        rw [hl _ b1] at h3; rw [hl _ a1]
        have := Real.log_le_log h4 h1
        simp only [End.sign] at h3 ⊢; linarith
  · contrapose!
    intro h
    rcases near_iff.1 h with h2 | ⟨h2, -, h3⟩
    · exact absurd h2 (hp u)
    · have h4 : 0 < u := lt_of_le_of_ne a1 fun h5 => h2 ((hn u).2 h5.symm)
      refine near_iff.2 (Or.inr ⟨fun h5 => (h4.trans_le h1).ne' ((hn v).1 h5), hp v, ?_⟩)
      rw [hl _ a1] at h3; rw [hl _ b1]
      have := Real.log_le_log h4 h1
      simp only [End.sign] at h3 ⊢; linarith

/-- **With its active piece the first path is on this piece.** -/
theorem first_piece (H : RunOK r e h) (hM : Middle r.M) (hN : r.noTransitions e d h) {n₀ : ℕ} (hs : r.single e d h (false, n₀))
    (hg : Sgl r e h (false, n₀)) : (r.all h).1.trace ∩ e.near d ⊆ (r.piece h (false, n₀)).trace := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨m, m0, m1⟩ := exists_end (H.ord false) (H.val false) (H.reg false)
  obtain ⟨n, hn, h2⟩ := (pth_pieces H false m0 m1).1 hz
  by_cases hnn : n = n₀
  · rw [hnn] at h2; exact h2
  exfalso
  by_cases hr : ((psg r h false).cursor n).w.ready
  · exact disjoint_left.1 (hs.2.2.1 (false, n) ⟨(used_iff false m0 m1 n).2 hn, hr⟩ fun h => hnn (congrArg Prod.snd h)) h2 hz'
  obtain ⟨τ, t1, t2, t3, t4⟩ := times (H.ord false) (H.val false) (H.reg false) m0
  have hst : ∀ n, 0 < n → n ≤ m → r.disk.chart (bp r.s (τ n)) ∉ e.near d := fun n h3 h4 => by
    have h5 := hN (false, n) ((used_iff false m0 m1 n).2 h4) h3
    rw [H.piece_start (nd_le m0 h4), (t1 n h4).tip] at h5
    exact h5
  rw [H.piece_trace (nd_le m0 hn)] at h2
  obtain ⟨q, hq, rfl⟩ := h2
  cases e
  · have h3 : n₀ = 0 := hg.away rfl
    have hn0 : 0 < n := by omega
    have key : ∀ y, τ n ≤ y → r.disk.chart (bp r.s y) ∉ End.bottom.near d := fun y hy =>
      (disk_mono hM (t4 n hn) hy).1 (hst n hn0 hn)
    rcases hn.lt_or_eq with h4 | rfl
    · rw [conn_mid (H.ord false) (H.val false) (H.reg false) (nd_le m0 (show n + 1 ≤ m from h4)) hr (t1 n hn) (t1 (n + 1) h4)] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      exact key y hy.1 hz'
    · rw [conn_end (H.ord false) (H.val false) (H.reg false) m0 m1 hr (t1 n hn)] at hq
      rcases hq with rfl | ⟨y, hy, rfl⟩
      · have h5 : r.frame h (false, 0) pole = pole := H.mid.emb.inf
        rw [h5] at hz'
        rcases near_iff.1 hz' with h6 | h6
        · exact OnePoint.infty_ne_coe 0 h6
        · exact h6.2.1 rfl
      · exact key y hy hz'
  · have h3 : (stg (psg r h false) n₀).life = ⊤ := hg.into (by simp [Leg.away])
    have h4 : n₀ = m := by
      have h5 : isLast (psg r h false).k (psg r h false).side ((psg r h false).cursor n₀) := by
        unfold isLast; rw [ite_eq_left (show ((psg r h false).cursor n₀).w.ready from hg.rdy)]; exact h3
      have h6 : ((psg r h false).cursor (n₀ + 1)).done = true := by rw [done_of_last hg.run h5]; rfl
      have := (length_eq hg.run h6).symm.trans (length_eq m0 m1)
      omega
    have h5 : n < m := by omega
    rw [conn_mid (H.ord false) (H.val false) (H.reg false) (nd_le m0 (show n + 1 ≤ m from h5)) hr (t1 n hn) (t1 (n + 1) h5)] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    exact (disk_mono hM ((t4 n hn).trans hy.1) hy.2).2 (hst (n + 1) (Nat.succ_pos n) h5) hz'

/-! ### The two ends of the first path -/

theorem sh_mem (H : RunOK r e h) {y : ℝ} (hy : 0 ≤ y) : sh r h y ∈ (r.all h).1.trace := by
  have h1 := H.frame_rim true
  simp only [ite_true] at h1
  rw [← h1]
  exact ⟨_, rim_real (show 0 ≤ r.s.opp.sign * (r.s.opp.sign * y) by rwa [sgn]), rfl⟩

theorem frame_pole (H : RunOK r e h) : r.frame h (true, 0) pole = pt 0 := by
  show r.disk.chart ((r.up h).retained.chart (exchange pole)) = _
  rw [N6_3.exchange_pole, H.up_end.ends.1, H.mid.ends.1]

theorem sh_zero (H : RunOK r e h) : sh r h 0 = pole := by
  show r.disk.chart ((r.up h).retained.chart (exchange (realPt (r.s.opp.sign * 0)))) = _
  rw [mul_zero, realPt_zero, N17_2Ends.exchange_pt_zero, H.up_end.ends.2, H.mid.ends.2]

theorem sh_ne (H : RunOK r e h) (y : ℝ) : sh r h y ≠ pt 0 := fun h1 =>
  OnePoint.coe_ne_infty _ ((H.frame_cht true).inj (realPt_mem _) N17_2Chart.pole_mem (h1.trans (frame_pole H).symm))

theorem head_set (H : RunOK r e h) (y : ℝ) : IsClosed (sh r h '' Icc 0 y) ∧ IsPreconnected (sh r h '' Icc 0 y) :=
  ⟨(isCompact_Icc.image (sh_cont H)).isClosed, isPreconnected_Icc.image _ (sh_cont H).continuousOn⟩

theorem tail_set (H : RunOK r e h) (y : ℝ) :
    IsClosed (insert (pt 0) (sh r h '' Ici y)) ∧ IsPreconnected (insert (pt 0) (sh r h '' Ici y)) := by
  have hlim : Tendsto (sh r h) atTop (𝓝 (pt 0)) := by
    have h1 := (H.frame_cht true).cont _ N17_2Chart.pole_mem
    rw [ContinuousWithinAt, frame_pole H] at h1
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨far_pole _, Eventually.of_forall fun z => realPt_mem _⟩)
  refine ⟨?_, ?_⟩
  · -- complement
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    rw [mem_compl_iff, mem_insert_iff, not_or] at hz
    obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation hz.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (hV.mem_nhds h2))
    have h4 : IsClosed (sh r h '' Icc y N) := (isCompact_Icc.image (sh_cont H)).isClosed
    filter_upwards [hU.mem_nhds h1, h4.isOpen_compl.mem_nhds fun ⟨u, hu, h5⟩ => hz.2 ⟨u, hu.1, h5⟩] with w hw hw'
    rintro (rfl | ⟨u, hu, rfl⟩)
    · exact disjoint_left.1 h3 hw h2
    · by_cases h6 : u ≤ N
      · exact hw' ⟨u, ⟨hu, h6⟩, rfl⟩
      · exact disjoint_left.1 h3 hw (hN u (not_le.1 h6).le)
  · refine IsPreconnected.subset_closure (isPreconnected_Ici.image _ (sh_cont H).continuousOn) (subset_insert _ _) ?_
    refine insert_subset ?_ subset_closure
    exact mem_closure_of_tendsto hlim ((eventually_ge_atTop y).mono fun u hu => ⟨u, hu, rfl⟩)

end IGBlueprint.Lib.N12_2Fin
