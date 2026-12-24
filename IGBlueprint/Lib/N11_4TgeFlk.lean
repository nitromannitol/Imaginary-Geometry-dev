import IGBlueprint.Lib.N11_4TgeTal
import IGBlueprint.Lib.N11_4TgeSet
import IGBlueprint.Lib.N11_4TgfTim

/-! # Node 11.4, `HullStep`: a flank with a shield label at a key which fits

`KY J t`: the central arcs of the shield in base coordinates; compact. `flk_act`: the flank of the key is a way in the hull and then an arc of the shield; its arc `arcB` begins a
member of `tails (KY J t)`, leaves the hull at once, and what lies before it is in the hull or in `early`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Tga (wayBack farC tailOf flankB cutB)
open IGBlueprint.Lib.N11_4Tfa (flank_some flank_none path path_cont lev first_time near_eq cutOf_closed)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {J : Junction} {k : Key} {t : Side}

/-- The hull. -/
abbrev Hu (J : Junction) : Set Sph := backN J .redraw

theorem hu_closed (J : Junction) : IsClosed (Hu J) := isClosed_closure

theorem moved_seg (e : End) (m : ℝ) {F : ℝ → Sph} (hF : ContinuousOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    movedTo e m (seg F a b) = seg (fun u => dl e m (F u)) a b :=
  N11_1FinFin.map_path (seg_cont hF ha hb) (dl_cont e m).continuousOn

theorem base_path (D : ℝ) (c : Curve) (u : ℝ) : N11_4Tgf.base J D c u = dl J.e (mm J) (path J D c u) := by
  have h := N11_4Srb.zm_add J.e (J.deep D) (-mm J) (c.run (N11_4Tfa.dir J u))
  have e : J.deep D + -mm J = D := by unfold Junction.deep mm; ring
  have e' : ∀ q, N11_4Rdn.zm J.e (-mm J) q = dl J.e (mm J) q := fun q => by unfold N11_4Rdn.zm dl; rw [mul_neg, neg_neg]
  rw [e, e'] at h
  exact h.symm

/-- The central arcs of a shield, in base coordinates. -/
def KY (J : Junction) (t : Side) : Set Curve :=
  movedTo J.e (mm J) '' (J.edgeK J.h t ∩ ({y | y.trace ⊆ closure half} ∩ {y | y.finish ∉ J.e.near (-(20 * J.L))}))

theorem ky_compact (hJ : J.OK) (ht : Act J t) : compactCurves (KY J t) := by
  have h1 := N11_4Ar.isCompact_of_compactCurves (hJ.central.edgeCompact J.h t ht).1
  refine N10_9Fin.compact_curves ((h1.inter_right ?_).image (N17_2Chart.continuous_mapCurve (dl_cont _ _)))
  exact (N17_2Chart.isClosed_traceIn isClosed_closure).inter ((N10_9Fin.isOpen_near _ _).isClosed_compl.preimage N17_2Ends.continuous_finish)

theorem ky_mem (hJ : J.OK) (ht : Act J t) : ∀ c ∈ KY J t, c.Simple ∧ c.trace ⊆ closure half := by
  rintro _ ⟨y, ⟨hy, h1, -⟩, rfl⟩
  refine ⟨N6_5.simple_map_dilation ((hJ.central.edgeCompact J.h t ht).2 y hy).1 (Real.exp_pos _), ?_⟩
  rw [N11_4Sra.moved_trace]
  rintro _ ⟨q, hq, rfl⟩
  exact dl_cl.2 (h1 hq)

/-- The arcs in base coordinates without a condition at their end. -/
def KR (J : Junction) (t : Side) : Set Curve := movedTo J.e (mm J) '' (J.edgeK J.h t ∩ {y | y.trace ⊆ closure half})

theorem kr_compact (hJ : J.OK) (ht : Act J t) : compactCurves (KR J t) := by
  have h1 := N11_4Ar.isCompact_of_compactCurves (hJ.central.edgeCompact J.h t ht).1
  exact N10_9Fin.compact_curves ((h1.inter_right (N17_2Chart.isClosed_traceIn isClosed_closure)).image (N17_2Chart.continuous_mapCurve (dl_cont _ _)))

theorem kr_mem (hJ : J.OK) (ht : Act J t) : ∀ c ∈ KR J t, c.Simple ∧ c.trace ⊆ closure half := by
  rintro _ ⟨y, ⟨hy, h1⟩, rfl⟩
  refine ⟨N6_5.simple_map_dilation ((hJ.central.edgeCompact J.h t ht).2 y hy).1 (Real.exp_pos _), ?_⟩
  rw [N11_4Sra.moved_trace]
  rintro _ ⟨q, hq, rfl⟩
  exact dl_cl.2 (h1 hq)

/-- The possible cut arcs of a flank: from the hull up to a point at the level `-20L` of the shields. -/
def KH (J : Junction) (t : Side) : Set Curve := heads (KR J t) {q | q ∉ J.e.near (mm J - 20 * J.L)} ∩ {b | b.start ∈ Hu J}

theorem kh_compact (hJ : J.OK) (ht : Act J t) : IsCompact (KH J t) :=
  (heads_compact (kr_compact hJ ht) (fun c hc => (kr_mem hJ ht c hc).1) (N10_9Fin.isOpen_near _ _).isClosed_compl).inter_right
    ((hu_closed J).preimage N4_3Start.continuous_start)

/-- A point of a central arc up to the level `-20L`. -/
def OnY (J : Junction) (t : Side) (q : Sph) : Prop :=
  ∃ y ∈ J.edgeK J.h t, y.trace ⊆ closure half ∧ ∃ p ∈ y.trace, p ∉ bey J.e (-(20 * J.L)) ∧ dl J.e (mm J) p = q

/-- A point of a way through the tube. -/
def OnW (J : Junction) (t : Side) (q : Sph) : Prop := q ∈ Hu J ∧ ∃ p, (p ∈ etb J t ∨ p ∈ J.e.near (11 * J.L)) ∧ dl J.e (mm J) p = q

/-- What `Hull` asks of the arc of one flank. -/
structure ArcFit (J : Junction) (k : Key) (t : Side) : Prop where
  simple : (arcB J .redraw k t).Simple
  sub : (arcB J .redraw k t).trace ⊆ closure half
  start : (arcB J .redraw k t).start ∈ Hu J
  finish : (arcB J .redraw k t).finish ∈ farC J
  leave : ∀ r ∈ Ioc (0 : ℝ) 1, (arcB J .redraw k t).run r ∉ Hu J

theorem not_bey_level {r : ℝ} {q : Sph} (h : q ∈ extendedLevel J.e (-(r * J.L))) : q ∉ bey J.e (-(r * J.L)) := by
  have h1 := (N11_4Tfa.mem_level J).1 h
  intro k
  have k' : high (-(-(r * J.L))) (J.e.turn q) := k
  rw [neg_neg, N11_4Tfa.high_iff] at k'
  rcases k' with k' | k'
  · exact h1.1 k'
  · exact absurd h1.2 (ne_of_gt k')

theorem edge_hull (ht : Act J t) : wayBack J (J.edgePiece t) ⊆ Hu J := by
  refine Subset.trans (fun p hp => ?_) subset_closure
  exact Or.inr (mem_iUnion.2 ⟨t, mem_iUnion₂.2 ⟨_, flank_some ht, hp⟩⟩)

/-- **A flank with a shield label.** -/
theorem flk_act (hJ : J.OK) (ht : Act J t) {c : Curve} {D h : ℝ} (hc : halfChord c) (sc : c.Simple) (hf : J.flankOK (J.flank .redraw t) t D h c)
    (hk : k.1 t = J.nearArc (J.deep D) c) :
    ArcFit J k t ∧ (∀ q ∈ (arcB J .redraw k t).trace, OnY J t q) ∧ (∀ q ∈ (flankB J k t).trace, OnW J t q ∨ OnY J t q) ∧
      (flankB J k t).trace ⊆ (Hu J ∪ early (Hu J) (cutB J .redraw k t)) ∪ (arcB J .redraw k t).trace ∧ N11_4Sqg.Ini (tails (KY J t) (Hu J)) (arcB J .redraw k t) ∧
      cutB J .redraw k t ∈ KH J t := by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  have hf' := hf
  rw [flank_some ht] at hf'
  obtain ⟨⟨-, -, u3⟩, h2⟩ := hf'
  have hB := hJ.models.edgeBox J.h t ht
  have hK := (hJ.central.edgeCompact J.h t ht).2
  obtain ⟨s, T, P, hv, hv', hw, h20, hm⟩ := N11_4Tfa.flank_more hL (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t ht) (fun y hy => (hK y hy).2.2.2.1) hc sc u3 h2
  have P' : N11_4Rfl.FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (path J D c) s T := P
  have h20' : path J D c T ∉ lev J 20 := h20
  obtain ⟨τ, hτ, hr, hτ', hte⟩ := first_time J P'.cont P'.t_mem P'.start h20'
  have hsI : s ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have hτI : τ ∈ I := ⟨hτ.1, hτ.2.trans P.t_mem.2⟩
  have hsτ : s < τ := by
    by_contra q
    exact hτ' (N11_4Tfa.lev_mono hL (by norm_num) (P'.near τ ⟨hτ.1, not_lt.1 q⟩ : path J D c τ ∈ lev J 4))
  have hw' : Way (J.A.edge J.h t) J.e (seg (path J D c) s 0) := hw
  have hg : cutOf J .redraw t D = (J.A.edge J.h t).gate J.e (J.deep D) := by unfold cutOf; rw [flank_some ht]; rfl
  set G := N11_4Tgf.base J D c with hG
  have eG : ∀ u, G u = dl J.e (mm J) (path J D c u) := base_path D c
  have cG : ContinuousOn G I := N11_4Tgf.base_cont D c
  have iG : InjOn G I := fun u hu v hv h => P'.inj hu hv (by rw [eG, eG] at h; simpa only [neg_dl] using congrArg (dl J.e (-mm J)) h)
  have hh : ∀ u ∈ I, G u ∈ closure half := fun u hu => by rw [eG]; exact dl_cl.2 (P'.half u hu)
  have e0 : k.1 t = seg (path J D c) 0 τ := hk.trans (near_eq hτI hr hte)
  have e1 : flankB J k t = seg G 0 τ := N11_4Tgf.flankB_seg I0 hτI e0
  have e2 : cutB J .redraw k t = seg G s τ := N11_4Tgf.cutB_seg hJ le_rfl hsI.1 hsτ.le hτI.2 e0
    (by rw [hg, N11_4Rdn.mem_gate]; exact hv) fun u hu hsu q => hv' u hu hsu (by rw [hg, N11_4Rdn.mem_gate] at q; exact q)
  -- the way lies in the hull
  have way : ∀ u ∈ Icc 0 s, G u ∈ Hu J ∧ (path J D c u ∈ etb J t ∨ path J D c u ∈ J.e.near (11 * J.L)) := fun u hu => by
    have hut : path J D c u ∈ (seg (path J D c) s 0).trace := by rw [seg_trace P'.cont hsI I0, uIcc_of_ge hsI.1]; exact mem_image_of_mem _ hu
    have huc := P'.half u ⟨hu.1, hu.2.trans hsI.2⟩
    refine ⟨?_, ?_⟩
    · rw [eG]
      exact edge_hull ht (mem_image_of_mem _ (Or.inr ⟨huc, mem_iUnion₂.2 ⟨_, ⟨hw'.2.1, hw'.2.2.2.1, hw'.2.2.2.2⟩, hut⟩⟩))
    · rcases (way_case (hJ.models.edgeThrough J.h t ht) hw'.2.2.2.1 hut huc).2 with h3 | ⟨j, hj, h3⟩
      · exact Or.inr (by rwa [show ((12 : ℝ) - 1) * J.L = 11 * J.L by ring] at h3)
      · exact Or.inl (mem_iUnion₂.2 ⟨j, hj, subset_closure h3⟩)
  have notS : G τ ∉ Hu J := fun q => by
    have q1 := (back_cup hJ q).2
    rw [eG] at q1
    exact hτ' (N11_4Rdn.near_mono (by linarith) (dl_near.1 (N11_4Sra.not_bey (r' := -(5 * J.L)) (by linarith) q1)))
  have hy : seg (path J D c) s T ∈ J.edgeK J.h t := P'.arc
  have hyt : ∀ u ∈ Icc s T, path J D c u ∈ (seg (path J D c) s T).trace := fun u hu =>
    (N11_4Rdn.seg_mem P'.cont hsI P.t_mem P.s_mem.2).2 ⟨u, hu, rfl⟩
  have hys : (seg (path J D c) s T).trace ⊆ closure half := fun q hq => by
    obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem P'.cont hsI P.t_mem P.s_mem.2).1 hq
    exact P'.half u ⟨hsI.1.trans hu.1, hu.2.trans P.t_mem.2⟩
  have hY : seg G s T ∈ KY J t := by
    refine ⟨_, ⟨hy, hys, ?_⟩, ?_⟩
    · show (seg (path J D c) s T).finish ∉ _
      rw [(seg_ends P'.cont hsI P.t_mem).2]; exact h20
    · rw [moved_seg _ _ P'.cont hsI P.t_mem]
      congr 1; funext u; exact (eG u).symm
  obtain ⟨σ, hσ, s1, s2, s3, s4, s5, s6, s7, s8, s', hs', s9, s10⟩ := tail_pack cG iG (hu_closed J) hsI P.t_mem hτ.2 ⟨s, ⟨le_rfl, hsτ.le⟩, (way s ⟨hsI.1, le_rfl⟩).1⟩ notS
  have e3 : arcB J .redraw k t = seg G σ τ := by unfold arcB; rw [e2]; exact s2
  have nb : ∀ u ∈ Icc 0 τ, path J D c u ∉ bey J.e (-(20 * J.L)) := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | h
    · exact not_bey_level hte
    · exact near_bey (hr u ⟨hu.1, h⟩)
  have onY : ∀ u ∈ Icc s τ, OnY J t (G u) := fun u hu =>
    ⟨_, hy, hys, _, hyt u ⟨hu.1, hu.2.trans hτ.2⟩, nb u ⟨hsI.1.trans hu.1, hu.2⟩, (eG u).symm⟩
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := clk cG hsI hτI hsτ
  obtain ⟨χ, w1, w2, w3, w4, w5⟩ := clk cG hsI P.t_mem (hsτ.trans_le hτ.2)
  rw [e1]
  refine ⟨⟨e3 ▸ s3, ?_, ?_, ?_, e3 ▸ s7⟩, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
  · rw [e3]; intro q hq
    obtain ⟨u, hu, rfl⟩ := (s4 q).1 hq
    exact hh u ⟨hsI.1.trans (hσ.1.trans hu.1), hu.2.trans hτI.2⟩
  · rw [e3, s5]; exact s1
  · rw [e3, s6]
    refine ⟨hh τ hτI, fun q => hτ' ?_⟩
    rw [eG] at q
    exact N11_4Rdn.near_mono (by linarith) (dl_near.1 q)
  · rw [e3] at hq
    obtain ⟨u, hu, rfl⟩ := (s4 q).1 hq
    exact onY u ⟨hσ.1.trans hu.1, hu.2⟩
  · obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem cG I0 hτI hτ.1).1 hq
    rcases le_total u s with h | h
    · exact Or.inl ⟨(way u ⟨hu.1, h⟩).1, _, (way u ⟨hu.1, h⟩).2, (eG u).symm⟩
    · exact Or.inr (onY u ⟨h, hu.2⟩)
  · obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem cG I0 hτI hτ.1).1 hq
    rcases le_total u s with h | h
    · exact Or.inl (Or.inl (way u ⟨hu.1, h⟩).1)
    · rcases le_total u σ with h' | h'
      · exact Or.inl (Or.inr (by
          have hu1 : u ∈ Icc s τ := ⟨h, hu.2⟩
          have hσ1 : σ ∈ Icc s τ := ⟨hσ.1, hσ.2.le⟩
          rw [e2]
          exact ⟨ψ u, (p1 u hu1).1, ψ σ, (p1 σ hσ1).1, p2 hu1 hσ1 h', (p1 u hu1).2, by rw [(p1 σ hσ1).2]; exact s1⟩))
      · exact Or.inr (by rw [e3]; exact (s4 _).2 ⟨u, ⟨h', hu.2⟩, rfl⟩)
  · rw [e3]
    exact ⟨_, ⟨_, hY, s', hs', s9, rfl⟩, s10⟩
  · have ts : τ ∈ Icc s T := ⟨hsτ.le, hτ.2⟩
    obtain ⟨y, ⟨hy1, hy2, -⟩, hy3⟩ := hY
    refine ⟨⟨_, ⟨y, ⟨hy1, hy2⟩, hy3⟩, χ τ, (w1 τ ts).1, ?_, ?_⟩, ?_⟩
    · rw [(w1 τ ts).2]
      show G τ ∉ _
      intro q
      rw [eG] at q
      have := dl_near.1 q
      rw [show mm J - 20 * J.L - mm J = -(20 * J.L) by ring] at this
      exact hτ' this
    · rw [e2, ← w3, w5 s ⟨le_rfl, ts.1.trans ts.2⟩ τ ts]
    · show (cutB J .redraw k t).start ∈ Hu J
      rw [e2, (seg_ends cG hsI hτI).1]; exact (way s ⟨hsI.1, le_rfl⟩).1

end IGBlueprint.Lib.N11_4Tge
