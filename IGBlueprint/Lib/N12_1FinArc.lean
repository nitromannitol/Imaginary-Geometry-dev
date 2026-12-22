import IGBlueprint.Lib.N12_1FinGeo
import IGBlueprint.Lib.N9_3FinCount
import IGBlueprint.Lib.N7_3FinDone

/-!
# Node 12.1: the two ends of the arc of a pass

`trav_far`: the chart of the domain that remains after a walk agrees with the identity near the pole up to
a symmetric map. `arc_start`, `arc_past`, `arc_end`: the arc of a regular pass has the germ of its first
piece at the root and the germ of its last piece at the pole.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht cht_exchange pieceOf step_past piece_facts)
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N7_3Fin

theorem pole_not_shut (s : Side) : pole ∉ shut s := by
  rintro ⟨x, -, h⟩
  exact OnePoint.coe_ne_infty _ h

theorem closed_trace (c : Curve) : IsClosed c.trace := N9_8.isClosed_trace c

theorem trav_pole {s : Side} {f : SphereMap} {P : Curve} (h : Trav s f P) : pole ∉ P.trace := fun hm => by
  have h1 : pole ∈ f '' shut s := by rw [h.left]; exact .inr hm
  obtain ⟨q, hq, e⟩ := h1
  exact pole_not_shut s (h.emb.inj (shut_sub s hq) N17_2Chart.pole_mem (e.trans h.emb.inf.symm) ▸ hq)

theorem frontier_emb {f : SphereMap} (hf : Cht f) : frontier (f '' half) ⊆ f '' (closure half \ half) := by
  have hKc : IsClosed (f '' closure half) :=
    (isClosed_closure.isCompact.image_of_continuousOn hf.cont).isClosed
  rw [hf.isOpen_image.frontier_eq]
  rintro x ⟨hx, hn⟩
  obtain ⟨p, hp, rfl⟩ := closure_minimal (image_mono subset_closure) hKc hx
  exact ⟨p, ⟨hp, fun h => hn ⟨p, h, rfl⟩⟩, rfl⟩

/-- **The chart of a walk near the pole.** -/
theorem trav_far {s : Side} {f : SphereMap} {P : Curve} (h : Trav s f P) :
    LC (f ∘ exchange) (id ∘ exchange) := by
  have hf := h.emb.cht
  have hid : Cht id := Emb.id.cht
  have hcx := N17_2Rev.continuous_exchange
  -- points near the root of the exchanged plane avoid the walk
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, exchange (pt z) ∉ P.trace := by
    have h2 : Continuous fun z : ℂ => exchange (pt z) := hcx.comp OnePoint.continuous_coe
    refine h2.continuousAt.eventually ((closed_trace P).isOpen_compl.mem_nhds ?_)
    show exchange (pt 0) ∈ P.traceᶜ
    rw [N17_2Ends.exchange_pt_zero]
    exact trav_pole h
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 h1
  set D : Set Sph := pt '' {z : ℂ | 0 < z.im ∧ ‖z‖ < r} with hD
  have hDh : D ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact mem_half.2 hz.1
  have hEh : exchange '' D ⊆ half := by
    rintro _ ⟨p, hp, rfl⟩; exact N17_2Raw.mapsTo_exchange_half (hDh hp)
  have hE : exchange '' D ⊆ f '' half := by
    refine N14_1.subset_of_frontier (((conv_half r).image _ OnePoint.continuous_coe.continuousOn).image _
      hcx.continuousOn) hf.isOpen_image ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hfr
      have hzh : exchange (pt z) ∈ half := N17_2Raw.mapsTo_exchange_half (mem_half.2 hz.1)
      obtain ⟨p, ⟨hp, hpn⟩, e⟩ := frontier_emb hf hfr
      rcases closed_cases hp with h2 | rfl | ⟨x, rfl⟩
      · exact hpn h2
      · rw [h.emb.inf] at e
        exact N17_2Comp.pole_not_mem_half (e ▸ hzh)
      · rcases le_total 0 (s.sign * x) with hx | hx
        · obtain ⟨g, hg, -⟩ := h.real
          rw [hg x hx] at e
          exact realPt_not_half _ (e ▸ hzh)
        · have h3 : f (realPt x) ∈ f '' shut s := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          rw [h.left, e] at h3
          rcases h3 with ⟨y, -, h3⟩ | h3
          · exact realPt_not_half y (h3 ▸ hzh)
          · exact h1 (by simpa using hz.2) h3
    · have h2 : Tendsto (fun p => exchange (f (exchange p))) (𝓝[half] (pt 0)) (𝓝 (pt 0)) := by
        have h3 : ContinuousWithinAt (f ∘ exchange) half (pt 0) :=
          ((hf.comp cht_exchange).cont _ (mem_cl.2 le_rfl)).mono subset_closure
        have h4 := (hcx.continuousAt.comp_continuousWithinAt h3).tendsto
        have e : (exchange ∘ (f ∘ exchange)) (pt 0) = pt 0 := by
          simp only [Function.comp_apply, N17_2Ends.exchange_pt_zero, h.emb.inf, N17_2Ends.exchange_pole]
        rwa [e] at h4
      have h5 : ∀ᶠ p in 𝓝[half] (pt 0), exchange (f (exchange p)) ∈ pt '' ball (0 : ℂ) r :=
        h2.eventually ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hr, rfl⟩)
      have hne : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_cl.2 le_rfl)
      obtain ⟨p, ⟨w, hw, hwe⟩, hp⟩ := (h5.and self_mem_nhdsWithin).exists
      have h6 : f (exchange p) ∈ half := h.emb.up (N17_2Raw.mapsTo_exchange_half hp)
      have h7 : pt w ∈ half := hwe ▸ N17_2Raw.mapsTo_exchange_half h6
      refine ⟨f (exchange p), ⟨pt w, ⟨w, ⟨mem_half.1 h7, mem_ball_zero_iff.1 hw⟩, rfl⟩, ?_⟩,
        ⟨_, N17_2Raw.mapsTo_exchange_half hp, rfl⟩⟩
      rw [hwe, ex_ex]
  refine lc_of_regions (hf.comp cht_exchange) (hid.comp cht_exchange) ?_ hr (fun z hz _ => ?_) fun z hz hzr => ?_
  · show f (exchange (pt 0)) = exchange (pt 0)
    rw [N17_2Ends.exchange_pt_zero, h.emb.inf]
  · refine ⟨exchange (f (exchange (pt z))), N17_2Raw.mapsTo_exchange_half (h.emb.up
      (N17_2Raw.mapsTo_exchange_half (mem_half.2 hz))), ?_⟩
    exact ex_ex _
  · obtain ⟨p, hp, e⟩ := hE ⟨_, ⟨z, ⟨hz, hzr⟩, rfl⟩, rfl⟩
    refine ⟨exchange p, N17_2Raw.mapsTo_exchange_half hp, ?_⟩
    show f (exchange (exchange p)) = _
    rw [ex_ex, e]; rfl

theorem trav_root {s : Side} {f : SphereMap} {P c : Curve} (h : Trav s f P) (hP : P.Simple) (hc : Walk s c) :
    pt 0 ∉ f '' c.trace := by
  rintro ⟨q, hq, e⟩
  have h1 : q ∈ shut s := h.of_trace (hc.sub hq) (by rw [e, ← h.walk.start]; exact start_mem P)
  rw [hc.shut_inter hq h1, ← h.tip, ← h.walk.start] at e
  exact finish_ne hP e

theorem image_closed {f : SphereMap} (hf : Cht f) {c : Curve} (hc : c.trace ⊆ closure half) :
    IsClosed (f '' c.trace) :=
  ((closed_trace c).isCompact.image_of_continuousOn (hf.cont.mono hc)).isClosed

/-! ### The pieces of a regular pass -/

variable {p : Pass}

theorem piece_walk (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h : (p.cursor n).done = false) :
    Walk p.side (pieceOf p.k p.side (p.cursor n)) ∧ (pieceOf p.k p.side (p.cursor n)).Simple := by
  have hS := (st_all hk hu hR n h).1
  unfold pieceOf
  by_cases hr : (p.cursor n).w.ready
  · rw [ite_eq_left hr]
    exact ⟨(hR n h hr).walk, (hR n h hr).simple⟩
  · rw [ite_eq_right hr]
    by_cases hE : (p.cursor n).w.sites p.side ∩ p.side.ray = ∅
    · rw [ite_eq_left hE]
      exact ⟨(last_alongRay p.side).walk, (last_alongRay p.side).simple⟩
    · rw [ite_eq_right hE]
      have h1 := conn_facts hk hS.ord hS.trav hS.hgt (hS.hgt.thr hk hS.ord hr) hE
      obtain ⟨h2, h3, -⟩ := trav_translate h1.1
      exact ⟨h2.walk, h3⟩

/-- The next past of a cursor. -/
theorem past_next (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h : (p.cursor n).done = false) :
    (p.cursor (n + 1)).past.Simple ∧ (p.cursor (n + 1)).past.start = pt 0 ∧ (p.cursor (n + 1)).past.trace =
      (p.cursor n).past.trace ∪ (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace := by
  have hS := (st_all hk hu hR n h).1
  obtain ⟨h1, h2⟩ := piece_walk hk hu hR h
  rw [cursor_succ, step_past h]
  obtain ⟨h3, h4, -, h5⟩ := hS.trav.ext h1 h2
  exact ⟨h3, h4.start, h5⟩

theorem past_simple (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} (hn : 1 ≤ n)
    (h : (p.cursor n).done = false) : (p.cursor n).past.Simple := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (past_next hk hu hR (not_done_of_succ h)).1

theorem near_step (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} (hn : 1 ≤ n)
    (h : (p.cursor n).done = false) :
    Near (pt 0) (p.cursor (n + 1)).past.trace (p.cursor n).past.trace := by
  have hS := (st_all hk hu hR n h).1
  obtain ⟨h1, h2⟩ := piece_walk hk hu hR h
  rw [(past_next hk hu hR h).2.2]
  exact near_union (image_closed hS.trav.emb.cht h1.sub)
    (trav_root hS.trav (past_simple hk hu hR hn h) h1)

/-- The first piece of the pass. -/
def fstPiece (p : Pass) : Curve := pieceOf p.k p.side (p.cursor 0)

theorem near_first (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h : (p.cursor n).done = false) : Near (pt 0) (p.cursor (n + 1)).past.trace (fstPiece p).trace := by
  induction n with
  | zero =>
    obtain ⟨h1, h2⟩ := piece_walk hk hu hR h
    refine Near.rfl' ?_
    rw [(past_next hk hu hR h).2.2]
    have e1 : (p.cursor 0).past.trace = {pt 0} := DefectA06.trace_const _
    have e2 : (p.cursor 0).chart = id := rfl
    rw [e1, e2, image_id, union_eq_self_of_subset_left]
    · rfl
    · rw [singleton_subset_iff, ← h1.start]; exact start_mem _
  | succ n ih => exact (near_step hk hu hR (Nat.le_add_left 1 n) h).trans (ih (not_done_of_succ h))

theorem fst_simple (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) :
    (fstPiece p).Simple ∧ (fstPiece p).start = pt 0 :=
  have h := piece_walk (n := 0) hk hu hR rfl
  ⟨h.2, h.1.start⟩

theorem past_start (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} (hn : 1 ≤ n)
    (h : (p.cursor n).done = false) : Rel stubSeq (p.cursor n).past (fstPiece p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 := not_done_of_succ h
  obtain ⟨h1, h2, -⟩ := past_next hk hu hR h0
  obtain ⟨h3, h4⟩ := fst_simple hk hu hR
  exact rel_of_near h1 h3 (h2.trans h4.symm) (h2 ▸ near_first hk hu hR h0)

theorem arc_eq {n : ℕ} (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    p.arc = (p.cursor (n + 1)).past := by
  unfold Pass.arc; rw [length_eq h0 h1]

theorem arc_start (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    Rel stubSeq p.arc (fstPiece p) := by
  rw [arc_eq h0 h1]
  obtain ⟨h2, h3, -⟩ := past_next hk hu hR h0
  obtain ⟨h4, h5⟩ := fst_simple hk hu hR
  exact rel_of_near h2 h4 (h3.trans h5.symm) (h3 ▸ near_first hk hu hR h0)

theorem arc_past (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} (hn : 1 ≤ n)
    (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    Rel stubSeq p.arc (p.cursor n).past :=
  flt_st.trans (arc_start hk hu hR h0 h1) (past_start hk hu hR hn h0).symm

/-- The last piece of the pass. -/
theorem last_piece (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    (pieceOf p.k p.side (p.cursor n)).finish = pole := by
  have hl := last_of_done hk hu hR h0 h1
  have h2 := (last_facts hk (st_all hk hu hR n h0).1 (hR n h0) hl).1.fin
  have e : pieceOf p.k p.side (p.cursor n) = lastCurve p.k p.side (p.cursor n) := by
    unfold isLast at hl
    unfold pieceOf lastCurve
    by_cases hr : (p.cursor n).w.ready
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr] at hl ⊢
      rw [ite_eq_right hr, ite_eq_left hl]
  rw [e, h2]

theorem near_pole (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    Near pole p.arc.trace ((p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace) := by
  have hS := (st_all hk hu hR n h0).1
  rw [arc_eq h0 h1, (past_next hk hu hR h0).2.2, union_comm]
  exact near_union (closed_trace _) (trav_pole hS.trav)

/-- **The germ of the arc at the pole.** -/
theorem arc_end (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h0 : (p.cursor n).done = false) (h1 : (p.cursor (n + 1)).done = true) :
    Rel stubSeq p.arc.rev ((pieceOf p.k p.side (p.cursor n)).map (p.cursor n).chart).rev := by
  have hS := (st_all hk hu hR n h0).1
  obtain ⟨h2, h3⟩ := piece_walk hk hu hR h0
  have hc := hS.trav.emb
  obtain ⟨-, m2, m3⟩ := map_facts h2.sub hc.cont
  have hg := (end_at hk hu hR h0 h1).1
  have e1 : p.arc.rev.start = pole := by rw [N31_6.start_rev]; exact hg.2.1.2.1
  refine rel_of_near (N14_1.simple_rev hg.2.2.1) (N14_1.simple_rev (simple_map h3 h2.sub hc.cont hc.inj)) ?_ ?_
  · rw [e1, N31_6.start_rev, m2, last_piece hk hu hR h0 h1, hc.inf]
  · rw [e1, N14_1.trace_rev_eq, N14_1.trace_rev_eq, m3]
    exact near_pole hk hu hR h0 h1

end IGBlueprint.Lib.N12_1Fin
