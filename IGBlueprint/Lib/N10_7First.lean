import IGBlueprint.Lib.N10_7Start
import IGBlueprint.Lib.N10_7Count
import IGBlueprint.Lib.N9_3_CursorFacts
import IGBlueprint.Lib.N4_3Start

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! A later piece is never the single piece near an end: at the leading end of the first walk
the first piece already passes through the end, and the later pieces of the second walk miss
its starting point, which lies at the top end. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry

/-- The first segment of a walk which runs for two steps leaves the origin. -/
theorem first_past_leaves (p : Pass)
    (hpath : (p.cursor 0).w.ready →
      (sampleStage (p.k, (p.cursor 0).w, (p.cursor 0).h)).generated ∧
        (sampleStage (p.k, (p.cursor 0).w, (p.cursor 0).h)).path.Simple)
    (hnd : (p.cursor 1).done = false) :
    ∃ q ∈ (p.cursor 1).past.trace, q ≠ pt 0 := by
  have h1 : p.cursor 1 = (p.cursor 0).step p.k p.side := rfl
  have hnd0 : (p.cursor 0).done = false := rfl
  have hpast0 : (p.cursor 0).past = Curve.const (pt 0) := rfl
  have hchart0 : (p.cursor 0).chart = id := rfl
  have key : ∀ d : Curve, d.start = pt 0 → d.finish ≠ pt 0 →
      (p.cursor 1).past = (p.cursor 0).past.join (d.map (p.cursor 0).chart) →
      ∃ q ∈ (p.cursor 1).past.trace, q ≠ pt 0 := by
    intro d hds hdf he
    rw [he, hpast0, hchart0, curve_map_id, const_join_eq hds]
    exact ⟨d.finish, mem_image_of_mem _ (show (1 : ℝ) ∈ unitInterval by simp), hdf⟩
  by_cases hr : (p.cursor 0).w.ready
  · obtain ⟨hgen, hs⟩ := hpath hr
    have hst : (sampleStage (p.k, (p.cursor 0).w, (p.cursor 0).h)).path.start = pt 0 := by
      rw [N4_3Start.path_start hgen]; exact N8_2PocketTop.realPt_zero
    refine key _ hst (fun hf => ?_) ?_
    · exact zero_ne_one (hs (show (0 : ℝ) ∈ unitInterval by simp)
        (show (1 : ℝ) ∈ unitInterval by simp) (hst.trans hf.symm))
    · rw [h1]
      unfold Cursor.step
      rw [if_neg (by rw [hnd0]; decide), if_pos hr]
      unfold Cursor.activeStep
      dsimp only
      split
      · rfl
      · rfl
  · have hstep : p.cursor 1 = (p.cursor 0).connect p.k p.side := by
      rw [h1]
      unfold Cursor.step
      rw [if_neg (by rw [hnd0]; decide), if_neg hr]
    by_cases hE : (p.cursor 0).w.sites p.side ∩ p.side.ray = ∅
    · exfalso
      rw [hstep] at hnd
      unfold Cursor.connect at hnd
      dsimp only at hnd
      rw [if_pos hE] at hnd
      exact Bool.false_ne_true hnd.symm
    · have hEne : ((p.cursor 0).w.sites p.side ∩ p.side.ray).Nonempty :=
        Set.nonempty_iff_ne_empty.2 hE
      set x := p.side.sign * sInf (abs '' ((p.cursor 0).w.sites p.side ∩ p.side.ray)) with hx
      have hx0 : x ≠ 0 := by
        have hfin : (abs '' ((p.cursor 0).w.sites p.side ∩ p.side.ray)).Finite :=
          ((N7_3Base.finite_sites p.side (p.cursor 0).w).inter_of_left _).image _
        obtain ⟨y, ⟨_, hyr⟩, hye⟩ := hfin.isClosed.csInf_mem (hEne.image _) hfin.bddBelow
        have hpos : 0 < sInf (abs '' ((p.cursor 0).w.sites p.side ∩ p.side.ray)) := by
          rw [← hye]
          exact abs_pos.2 fun h0 => by rw [h0] at hyr; simp [Side.ray] at hyr
        intro h0
        have h2 : p.side.sign * x = 0 := by rw [h0, mul_zero]
        rw [hx, ← mul_assoc, N7_2Algebra.Side.sign_sq, one_mul] at h2
        exact hpos.ne' h2
      refine key (linePiece 0 x) ?_ ?_ ?_
      · rw [N7_4.linePiece_start]; exact N8_2PocketTop.realPt_zero
      · rw [N7_4.linePiece_finish, ← N8_2PocketTop.realPt_zero]
        exact fun h => hx0 (N4_5D.realPt_inj h)
      · rw [hstep]
        unfold Cursor.connect
        dsimp only
        rw [if_neg hE]

/-- A segment after the first misses the origin. -/
theorem zero_notMem_segment (p : Pass)
    (hg : ∀ n, CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hgen : ∀ n, (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated)
    (hpath : (p.cursor 0).w.ready →
      (sampleStage (p.k, (p.cursor 0).w, (p.cursor 0).h)).path.Simple)
    {n : ℕ} (hn0 : n ≠ 0) (hn : n < p.length) : pt 0 ∉ (segment p n).trace := by
  intro hmem
  have hrun : ∀ m ≤ n, (p.cursor m).done = false := fun m hm =>
    Bool.eq_false_iff.2 (Nat.notMem_of_lt_sInf (lt_of_le_of_lt hm hn))
  have hnd := hrun n le_rfl
  have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  obtain ⟨q, hq, hq0⟩ := first_past_leaves p
    (fun hr => ⟨hgen 0 (hrun 0 (Nat.zero_le _)) hr, hpath hr⟩) (hrun 1 h1n)
  have hqn : q ∈ (p.cursor n).past.trace := by
    rw [past_trace p hg hgen 1 fun m hm => hrun m (le_trans hm.le h1n)] at hq
    rw [past_trace p hg hgen n fun m hm => hrun m hm.le]
    rcases hq with hq | hq
    · exact Or.inl hq
    · obtain ⟨m, hm, hqm⟩ := mem_iUnion₂.1 hq
      exact Or.inr (mem_iUnion₂.2 ⟨m, mem_Iio.2 (lt_of_lt_of_le hm h1n), hqm⟩)
  have hnc : ∀ c : Curve, q ∈ c.trace → c ≠ Curve.const (pt 0) := fun c hc h => by
    rw [h, N7_3Base.curve_trace_const] at hc
    exact hq0 hc
  have ha : (p.cursor n).past.Simple :=
    (hg n).piece.simple.resolve_left (hnc _ hqn)
  obtain ⟨d, hd, hm⟩ := step_join p (hg n) hnd (hgen n hnd)
  have hseg : segment p n = d := by
    unfold segment
    rw [hd]
    exact after_join_simple hm (hg n).piece.simple (hd ▸ (hg (n + 1)).piece.simple)
  have hc : ((p.cursor n).past.join d).Simple := by
    rw [← hd]
    refine (hg (n + 1)).piece.simple.resolve_left (hnc _ ?_)
    rw [hd, N42_1JoinGeometry.trace_join hm]
    exact Or.inl hqn
  rw [hseg] at hmem
  set a := (p.cursor n).past with had
  have has : a.start = pt 0 := (hg n).piece.start_eq
  have hne : a.start ≠ a.finish := fun h => zero_ne_one
    (ha (show (0 : ℝ) ∈ unitInterval by simp) (show (1 : ℝ) ∈ unitInterval by simp) h)
  by_cases hb : ∃ y ∈ unitInterval, d.run y ≠ d.run 0
  · have hbs := start_ne_finish_of_join_simple hm hc hb
    obtain ⟨θ, h0, h1, hpa, hpb⟩ := N1_1J.join_parts hm
      ⟨1, by simp, fun h => hne h.symm⟩ hbs
    have htr := N15_1.trace_part (a.join d) h0.le h1.le le_rfl
    rw [hpb] at htr
    rw [htr] at hmem
    obtain ⟨v, hv, hv0⟩ := hmem
    have hc0 : (a.join d).run 0 = pt 0 := by
      rw [← N1_1J.part_start (a.join d) 0 θ, hpa]; exact has
    have hv' := hc ⟨h0.le.trans hv.1, hv.2⟩ (show (0 : ℝ) ∈ unitInterval by simp)
      (hv0.trans hc0.symm)
    exact absurd (hv' ▸ hv.1) (not_le.2 h0)
  · push Not at hb
    obtain ⟨y, hy, hy0⟩ := hmem
    exact hne (has.trans (hy0.symm.trans ((hb y hy).trans hm.symm)))

/-- Almost surely the first stage of the second walk, if it samples one, has a simple path. -/
theorem down_first_simple_ae (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid) :
    ∀ᵐ h ∂r.law, ((r.up h).down.cursor 0).w.ready →
      (sampleStage ((r.up h).down.k, ((r.up h).down.cursor 0).w,
        ((r.up h).down.cursor 0).h)).path.Simple := by
  obtain ⟨_, hP, hgood, _, hfresh2, _⟩ :=
    IGBlueprint.Lib.N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk hv
  have := hP
  have hvalid : ∀ᵐ h ∂(passWord r.k r.s (r.u.inSide r.disk)).field r.k,
      (upPass r.k r.s (r.u.inSide r.disk) h).down.data.valid :=
    hgood.mono fun h hh => N7_2Algebra.Wall.valid_flip hh.1.2.2.2.2.2.2.1.1
  have hf := N9_3.CursorFacts hk r.s.opp
    (F := fun h => (upPass r.k r.s (r.u.inSide r.disk) h).down)
    (fun _ => rfl) (fun _ => rfl) hvalid hfresh2
  show ∀ᵐ h ∂(passWord r.k r.s (r.u.inSide r.disk)).field r.k, _
  filter_upwards [hf] with h hh
  intro hr
  exact ((hh 0).2.2 rfl hr).2.2.2.1

/-- A piece of the far leg after its first is never the single piece near the end. -/
theorem first107 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid)
    (r : SideRun) (d : ℝ) (h : Input107 k s e u r d) (hd : 0 < e.displacement r.u)
    (i : Leg) (hi : i.away e) (hn : i.2 ≠ 0) :
    ∀ᵐ h ∂r.law, ¬ r.single e d h i := by
  have hk' : ordinary r.k := h.1.symm ▸ hk
  have hv := input_wall_valid h
  have hM : Middle r.M := h.2.2.2.2.2.2.1
  have hd0 : 0 < d := h.2.2.2.2.2.2.2
  filter_upwards [walkFacts_ae r hk' hv, down_first_simple_ae r hk' hv] with f hf hsim hs
  obtain ⟨b, n⟩ := i
  have hn : n ≠ 0 := hn
  cases e with
  | bottom =>
    obtain rfl : b = false := hi
    have hb : 0 < r.u.bottom := hd
    obtain ⟨h0, hp⟩ := stochastic_first_zero hk' hM hf hv hb
    have hdis := hs.2.2.1 (false, 0) h0 (fun h => hn (congrArg Prod.snd h).symm)
    exact Set.disjoint_left.1 hdis hp (Or.inl rfl)
  | top =>
    obtain rfl : b = true := hi
    have hlen : n < (r.up f).down.length := hs.1.1
    have hc : ContinuousOn r.disk.chart (closure half) :=
      N8_2Pocket.continuousOn_incident hM r.s
    have hre := N7_3OnePass.retained_chart_continuousOn hf.up_good
    have hmaps : MapsTo ((r.up f).retained.chart ∘ exchange) (closure half) (closure half) :=
      fun _ hz => N7_3OnePass.pocket_maps hf.up_good.2.2.2.2.1
        (N7_3Pocket.exchange_mem_closure_half hz)
    have hsub : (segment (r.up f).down n).trace ⊆ closure half :=
      (segment_trace_subset _ hf.down_geom hf.down_gen hlen).trans hf.down_good.2.1.2.2
    have hpiece : (r.piece f (true, n)).trace =
        (r.disk.chart ∘ ((r.up f).retained.chart ∘ exchange)) ''
          (segment (r.up f).down n).trace := by
      show ((segment (r.up f).down n).map
        (r.disk.chart ∘ ((r.up f).retained.chart ∘ exchange))).trace = _
      exact curve_trace_map isClosed_closure.isCompact (hc.comp hre hmaps) hsub
    obtain ⟨_, hofd, _, _, _, _, _, hdp⟩ :=
      N7_3ActiveStep.full_ray_pocket_ext (c := r.M) (s := r.s) hM.2.1 hM.1
        (disjoint_middle_physicalRay hM r.s)
    have hdp' : r.disk.chart pole = pole := hdp
    have hinj : InjOn r.disk.chart (closure half) := hofd.2.2.2.2.1.2
    obtain ⟨_, hofr, _, _, _, _, _, hrp⟩ :=
      N7_3ActiveStep.full_ray_pocket_ext (c := (r.up f).arc) (s := (r.up f).side.opp)
        hf.up_good.2.2.1 hf.up_good.2.1 hf.up_good.2.2.2.1
    have hrp' : (r.up f).retained.chart pole = pole := hrp
    have hrinj : InjOn (r.up f).retained.chart (closure half) := hofr.2.2.2.2.1.2
    have hq : r.disk.chart ((r.up f).retained.chart (exchange (pt 0))) = pole := by
      rw [N7_4.exchange_pt_zero, hrp', hdp']
    have hqall : pole ∈ (shield (r.all f)).trace := by
      show pole ∈ (r.all f).2.rev.trace
      rw [N7_3Base.curve_trace_rev, second_walk_trace hM hf, hq]
      exact mem_insert _ _
    have hnear : pole ∈ End.top.near d := by
      show low (-d) (exchange pole)
      exact Or.inl N7_4.exchange_pole
    have hin : pole ∈ (shield (r.all f)).trace ∩ End.top.near d := ⟨hqall, hnear⟩
    rw [hs.2.2.2.1, hpiece] at hin
    obtain ⟨⟨z, hz, hzp⟩, _⟩ := hin
    have hzc := hsub hz
    have hpc : pt 0 ∈ closure half := by
      rw [← N8_2PocketTop.realPt_zero]; exact N4_5J.realPt_mem_closure 0
    have hz0 : z = pt 0 := by
      have h1 : (r.up f).retained.chart (exchange z) =
          (r.up f).retained.chart (exchange (pt 0)) :=
        hinj (hmaps hzc) (hmaps hpc) (hzp.trans hq.symm)
      exact N7_1C.exchange_injective (hrinj (N7_3Pocket.exchange_mem_closure_half hzc)
        (N7_3Pocket.exchange_mem_closure_half hpc) h1)
    exact zero_notMem_segment (r.up f).down hf.down_geom hf.down_gen hsim hn hlen (hz0 ▸ hz)

end IGBlueprint.Lib.N10_7
