import IGBlueprint.Lib.N12_1FinFst
import IGBlueprint.Lib.N7_3FinTwo

/-!
# Node 12.1: the germs of one pass

`one_tt`: the two ends of the arc of a pass along a wall `v` have the trivial common tail of the reference
germs, which depend only on the bottom and the top of `v`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N9_3Fin (pieceOf Cht cht_exchange)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk imgB measurable_imgB)

variable {k : ℝ} {s : Side} {v : Wall}

/-- The simple curves of the closed half-plane. -/
def SC : Set Curve := {c | c.Simple ∧ c.trace ⊆ closure half}

theorem measurableSet_sc : MeasurableSet SC := N4_5I.measurableSet_simple.inter measurableSet_sub

theorem sc_map {f : SphereMap} (hf : Cht f) {c : Curve} (hc : c ∈ SC) : c.map f ∈ SC := by
  refine ⟨simple_map hc.1 hc.2 hf.cont hf.inj, ?_⟩
  rw [(map_facts hc.2 hf.cont).2.2]
  rintro _ ⟨p, hp, rfl⟩
  exact hf.maps (hc.2 hp)

theorem sc_rev {c : Curve} (hc : c ∈ SC) : c.rev ∈ SC :=
  ⟨N14_1.simple_rev hc.1, by rw [N14_1.trace_rev_eq]; exact hc.2⟩

theorem sc_rel {f : SphereMap} (hf : Cht f) {c d : Curve} (hc : c ∈ SC) (hd : d ∈ SC) (h : Rel stubSeq c d) :
    Rel stubSeq (c.map f) (d.map f) := rel_map hf.cont hf.inj hc.1 hd.1 hc.2 hd.2 h

theorem refI_sc (hk : ordinary k) (b : ℝ) : ∀ᵐ c ∂refI k s b, c ∈ SC :=
  (refI_good hk b).mono fun _ hc => ⟨hc.1, hc.2.2.2⟩

theorem refT_sc (hk : ordinary k) (t : ℝ) : ∀ᵐ c ∂refT k s t, c ∈ SC :=
  (ae_map_iff measurable_exch.aemeasurable measurableSet_sc).2
    ((refI_sc hk t).mono fun _ hc => sc_map cht_exchange hc)

theorem ch_id (P : Measure Curve) : inChart id P = P := by
  unfold inChart
  rw [show (fun c : Curve => c.map id) = id from funext N61_1.map_id_curve, Measure.map_id]

/-- **Tail sets read in a chart near the pole.** -/
theorem pole_pull (hk : ordinary k) (t : ℝ) {F : SphereMap} (hF : Cht F) (hL : LC (F ∘ exchange) (id ∘ exchange))
    {N : Set Curve} (hN : Tl stubSeq N) (h0 : refT k s t N = 0) :
    ∃ B, Tl stubSeq B ∧ refT k s t B = 0 ∧ ∀ d ∈ SC, d ∈ B ↔ d.map F ∈ N := by
  have hNm := hN.measurable flt_st
  obtain ⟨B, hB, hBA⟩ := exists_tl flt_st (S := SC) (A := {d | d.map (cf F) ∈ N}) measurableSet_sc
    (measurable_cf hF hNm) fun x hx y hy hr => by
      show x.map (cf F) ∈ N ↔ y.map (cf F) ∈ N
      rw [cf_map F hx.2, cf_map F hy.2]
      exact hN.inv (sc_rel hF hx hy hr)
  have h1 := (refT_chart (s := s) hk t hF Emb.id.cht hL).2.2 N hN
  rw [ch_id, h0] at h1
  have h2 := h1.1
  rw [law_cf F ((refT_sc hk t).mono fun _ hc => hc.2)] at h2
  unfold inChart at h2
  rw [Measure.map_apply (measurable_cf hF) hNm] at h2
  refine ⟨B, hB, ?_, fun d hd => ?_⟩
  · refine measure_mono_null (t := {d | d.map (cf F) ∈ N} ∪ SCᶜ) (fun d hd => ?_)
      (measure_union_null h2 (refT_sc hk t))
    by_cases h3 : d ∈ SC
    · exact .inl ((hBA d h3).1 hd)
    · exact .inr h3
  · rw [hBA d hd]
    show d.map (cf F) ∈ N ↔ _
    rw [cf_map F hd.2]

/-- Slices of a null tail set. -/
theorem ref_slice {ρ σ : Measure Curve} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {G : Set (Curve × Curve)} (hG : Tl (two stubSeq stubSeq) G) (h0 : (ρ.prod σ) G = 0) :
    ∃ E, Tl stubSeq E ∧ ρ E = 0 ∧ ∀ c, c ∉ E ↔ σ (Prod.mk c ⁻¹' G) = 0 := by
  refine ⟨{c | σ (Prod.mk c ⁻¹' G) ≠ 0}, fun n => ?_, ?_, fun c => not_not⟩
  · obtain ⟨D, hD, rfl⟩ := hG n
    have hm : Measurable (stubSeq n) := (flt_st).meas n
    refine ⟨{z | σ {d | (z, stubSeq n d) ∈ D} ≠ 0}, ?_, rfl⟩
    have h1 : Measurable fun z => σ (Prod.mk z ⁻¹' ((fun p : Curve × Curve => (p.1, stubSeq n p.2)) ⁻¹' D)) :=
      measurable_measure_prodMk_left ((measurable_fst.prodMk (hm.comp measurable_snd)) hD)
    exact (h1 (measurableSet_singleton 0)).compl
  · have h1 := (Measure.measure_prod_null (hG.measurable (flt_st.two flt_st))).1 h0
    exact h1

/-! ### The last piece, given the past -/

/-- The bad pairs of an observation and a field. -/
def BadS (k : ℝ) (σ : Measure Curve) (G : Set (Curve × Curve)) (n : ℕ) : Set (Obs Unit × HField) :=
  {q | (q.1.2 n).2.1.ready ∧ σ (Prod.mk (q.1.2 n).1 ⁻¹' G) = 0 ∧ (pth (smo Unit k n q)).finish = pole ∧
    ((q.1.2 n).1, (imgB ((q.1.2 n).2.2, pth (smo Unit k n q))).rev) ∈ G}

theorem measurableSet_bad (σ : Measure Curve) [IsProbabilityMeasure σ] {G : Set (Curve × Curve)}
    (hG : MeasurableSet G) (n : ℕ) : MeasurableSet (BadS k σ G n) := by
  have h1 : Measurable fun q : Obs Unit × HField => (q.1.2 n).2.1 := (measurable_wat n).comp measurable_fst
  have h2 : Measurable fun q : Obs Unit × HField => (q.1.2 n).1 :=
    measurable_fst.comp ((measurable_at n).comp measurable_fst)
  have h3 : Measurable fun q : Obs Unit × HField => (q.1.2 n).2.2 :=
    measurable_snd.comp (measurable_snd.comp ((measurable_at n).comp measurable_fst))
  have h4 : Measurable fun q : Obs Unit × HField => pth (smo Unit k n q) := measurable_pth.comp (measurable_smo n)
  refine (h1 measurableSet_rdy).inter (MeasurableSet.inter ?_ ((h4 measurable_fin).inter ?_))
  · exact ((measurable_measure_prodMk_left hG).comp h2) (measurableSet_singleton 0)
  · exact (h2.prodMk (measurable_rev.comp (measurable_imgB.comp (h3.prodMk h4)))) hG

theorem bad_mem {σ : Measure Curve} {G : Set (Curve × Curve)} {n : ℕ} {o : Obs Unit} {c : Cursor}
    (e1 : o.2 n = N8_1Fin.st c) (hr : c.w.ready) (h3 : smp k (c.w, c.h) ∈ N8_1Fin.Reg)
    (h4 : (smp k (c.w, c.h)).path ∈ SC) (hF : Emb c.chart) (h0 : σ (Prod.mk c.past ⁻¹' G) = 0)
    (hfin : (smp k (c.w, c.h)).path.finish = pole)
    (hm : (c.past, ((smp k (c.w, c.h)).path.map c.chart).rev) ∈ G) : (o, c.h) ∈ BadS k σ G n := by
  have e2 : smo Unit k n (o, c.h) = smp k (c.w, c.h) := by
    unfold smo
    simp only [e1]
    rfl
  unfold BadS
  simp only [mem_ofPred_eq, e1, e2, pth_eq h3]
  refine ⟨hr, h0, hfin, ?_⟩
  have e3 : imgB ((N8_1Fin.st c).2.2, (smp k (c.w, c.h)).path) = (smp k (c.w, c.h)).path.map c.chart := by
    rw [imgB_eq h4.2]
    exact N17_2Chart.map_congr h4.2 (fill_bk hF.cont)
  rw [e3]
  exact hm

/-- The arc of a pass whose last cursor is ready. -/
theorem arc_ready {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ} (hn : 1 ≤ n)
    (h1 : (p.cursor n).done = false) (h2 : (p.cursor (n + 1)).done = true) (hr : (p.cursor n).w.ready)
    {σ : Measure Curve} {G : Set (Curve × Curve)} (hG : Tl (two stubSeq stubSeq) G)
    (h0 : σ (Prod.mk (p.cursor n).past ⁻¹' G) = 0) (hm : (p.arc, p.arc.rev) ∈ G) {o : Obs Unit}
    (e1 : o.2 n = N8_1Fin.st (p.cursor n))
    (h3 : smp p.k ((p.cursor n).w, (p.cursor n).h) ∈ N8_1Fin.Reg)
    (h4 : (smp p.k ((p.cursor n).w, (p.cursor n).h)).path ∈ SC) : (o, (p.cursor n).h) ∈ BadS p.k σ G n := by
  have hF := (st_all hk hu hR n h1).1.trav.emb
  have hend := arc_end hk hu hR h1 h2
  have hfin := last_piece hk hu hR h1 h2
  have hpast := arc_past hk hu hR hn h1 h2
  clear h1 h2
  generalize p.cursor n = c at *
  have e : pieceOf p.k p.side c = (smp p.k (c.w, c.h)).path := by
    unfold smp
    rw [ite_eq_left hr]
    exact ite_eq_left hr
  rw [e] at hend hfin
  have h6 : Rel (two stubSeq stubSeq) (p.arc, p.arc.rev)
      (c.past, ((smp p.k (c.w, c.h)).path.map c.chart).rev) := (rel_two flt_st flt_st).2 ⟨hpast, hend⟩
  have h5 : (c.past, ((smp p.k (c.w, c.h)).path.map c.chart).rev) ∈ G := (hG.inv h6).1 hm
  exact bad_mem e1 hr h3 h4 hF h0 hfin h5

theorem last_good (hk : ordinary k) (hv : v.valid) {G : Set (Curve × Curve)} (hG : Tl (two stubSeq stubSeq) G)
    (n : ℕ) : ∀ᵐ h ∂(passWord k s v).field k, ((upPass k s v h).cursor n).done = false →
      (obs k s (fun _ => ()) (fun _ => v) id n h, ((upPass k s v h).cursor n).h) ∉ BadS k (refT k s v.top) G n := by
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  have := refT_prob (s := s) hk.1 v.top
  have I := ind_all (P := (passWord k s v).field k) (s := s) (Y := fun _ : HField => ()) (U := fun _ => v)
    (H := id) hk (Eventually.of_forall fun _ => hv) (first hk hv) n
  refine (ae_restrict_iff'₀ I.nul).1 ((I.law.ae_iff (measurableSet_bad _ (hG.measurable
    (flt_st.two flt_st)) n).compl).2 ?_)
  refine (ae_restrict_iff'₀ I.nul).2 (I.inv.mono fun ω hS ha => ?_)
  have hS := hS ha
  set c := cur k s (fun _ => v) id n ω with hc
  have e : (obs k s (fun _ => ()) (fun _ => v) id n ω).2 n = N8_1Fin.st c := obs_self n ω
  have e1 : kap Unit k n (obs k s (fun _ => ()) (fun _ => v) id n ω) = c.w.field k := by
    show WK k ((obs k s (fun _ => ()) (fun _ => v) id n ω).2 n).2.1 = _
    rw [e]
    exact WK_eq hk hS.ord
  rw [e1]
  by_cases hr : c.w.ready
  swap
  · refine Eventually.of_forall fun g hb => hr ?_
    have := hb.1
    rw [show ((obs k s (fun _ => ()) (fun _ => v) id n ω, g) : Obs Unit × HField).1.2 n = _ from e] at this
    exact this
  by_cases h0 : refT k s v.top (Prod.mk c.past ⁻¹' G) = 0
  swap
  · refine Eventually.of_forall fun g hb => h0 ?_
    have := hb.2.1
    rw [show ((obs k s (fun _ => ()) (fun _ => v) id n ω, g) : Obs Unit × HField).1.2 n = _ from e] at this
    exact this
  have hF := hS.trav.emb
  obtain ⟨B, hB, hB0, hBN⟩ := pole_pull hk v.top hF.cht (trav_far hS.trav) (hG.fibre c.past) h0
  filter_upwards [smp_ae hk hr (last_null hk hS hr hB hB0),
    ae_field_fit (s := s) hk hr ⟨hS.ord, fun r hr' => hS.hgt.cum_opp hk hS.ord hr'⟩] with g h1 h2 hb
  obtain ⟨h3, h4⟩ := h2
  obtain ⟨-, -, b1, b2⟩ := hb
  have e2 : smo Unit k n (obs k s (fun _ => ()) (fun _ => v) id n ω, g) = smp k (c.w, g) := by
    unfold smo
    rw [show ((obs k s (fun _ => ()) (fun _ => v) id n ω, g) : Obs Unit × HField).1.2 n = _ from e]
    rfl
  rw [e2, pth_eq h3] at b1
  rw [e2, pth_eq h3, show ((obs k s (fun _ => ()) (fun _ => v) id n ω, g) : Obs Unit × HField).1.2 n = _ from e] at b2
  have h5 : (smp k (c.w, g)).path ∈ SC := ⟨h4.simple, h4.walk.sub⟩
  refine h1 b1 ((hBN _ (sc_rev h5)).2 ?_)
  have b3 : (imgB (bk c.chart, (smp k (c.w, g)).path)).rev ∈ Prod.mk c.past ⁻¹' G := b2
  rw [imgB_eq h5.2, N17_2Chart.map_congr h5.2 (fill_bk hF.cont),
    N3_2.rev_map isClosed_closure.isCompact h5.2 hF.cont] at b3
  exact b3

/-! ### The arc -/

theorem rev_ray (s : Side) {F : SphereMap} (hF : Emb F) :
    Rel stubSeq ((alongRay s).map F).rev ((alongRay s.opp).map (F ∘ exchange)) := by
  have h1 := ray_good s
  have h2 := ray_good s.opp
  have hs : (alongRay s) ∈ SC := ⟨h1.1, h1.2.2.2⟩
  have ho : (alongRay s.opp) ∈ SC := ⟨h2.1, h2.2.2.2⟩
  have hFe := hF.cht.comp cht_exchange
  obtain ⟨-, m2, m3⟩ := map_facts hs.2 hF.cont
  obtain ⟨n1, -, n3⟩ := map_facts ho.2 hFe.cont
  have hst : ((alongRay s).map F).rev.start = pole := by
    rw [N31_6.start_rev, m2, h1.2.2.1, hF.inf]
  refine rel_of_near (sc_rev (sc_map hF.cht hs)).1 (sc_map hFe ho).1 ?_ (Near.rfl' ?_)
  · rw [hst, n1, h2.2.1]
    show pole = F (exchange (pt 0))
    rw [N17_2Ends.exchange_pt_zero, hF.inf]
  · rw [N14_1.trace_rev_eq, m3, n3, image_comp]
    congr 1
    have key : ∀ σ : Side, exchange '' (alongRay σ).trace ⊆ (alongRay σ.opp).trace := fun σ => by
      rw [alongRay_trace, alongRay_trace]
      rintro _ ⟨p, hp | ⟨x, hx, hp⟩, rfl⟩
      · subst hp
        rw [N17_2Ends.exchange_pole, ← realPt_zero]
        exact .inr ⟨0, by simp, rfl⟩
      · subst hp
        rcases (show 0 ≤ σ.sign * x from hx).eq_or_lt with h | h
        · rw [(mul_eq_zero.1 h.symm).resolve_left (sign_ne σ), realPt_zero, N17_2Ends.exchange_pt_zero]
          exact .inl rfl
        · obtain ⟨y, hy, e⟩ := ex_ray (s := σ) ⟨x, h, rfl⟩
          exact .inr ⟨y, (show 0 < σ.opp.sign * y from hy).le, e⟩
    refine Subset.antisymm (fun p hp => ⟨exchange p, key s ⟨p, hp, rfl⟩, ex_ex p⟩) ?_
    have := key s.opp
    rwa [opp_opp] at this

/-- The arc of a pass whose last cursor is not ready. -/
theorem arc_idle {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {n : ℕ}
    (h1 : (p.cursor n).done = false) (h2 : (p.cursor (n + 1)).done = true) (hr : ¬ (p.cursor n).w.ready)
    {N : Set Curve} (hN : Tl stubSeq N) (h3 : refT p.k p.side p.data.top N = 0) : p.arc.rev ∉ N := by
  intro hm
  have hS := (st_all hk hu hR n h1).1
  have hend := arc_end hk hu hR h1 h2
  have hE' : (p.cursor n).w.sites p.side ∩ p.side.ray = ∅ := by
    have h3 := last_of_done hk hu hR h1 h2
    unfold isLast at h3
    rwa [ite_eq_right hr] at h3
  have ht := last_ray hk hS hr hE'
  have e : pieceOf p.k p.side (p.cursor n) = alongRay p.side := by
    unfold pieceOf
    rw [ite_eq_right hr]
    exact ite_eq_left hE'
  rw [e] at hend
  unfold refT refI inChart at h3
  rw [ite_eq_right (not_lt.2 ht), Measure.map_apply measurable_exch (hN.measurable flt_st),
    Measure.dirac_apply' _ (measurable_exch (hN.measurable flt_st))] at h3
  have h4 : (alongRay p.side.opp).map exchange ∉ N := fun h5 => by
    rw [indicator_of_mem (show alongRay p.side.opp ∈ (fun c : Curve => c.map exchange) ⁻¹' N from h5)] at h3
    exact one_ne_zero h3
  refine h4 ((hN.inv ?_).1 hm)
  refine flt_st.trans hend (flt_st.trans (rev_ray p.side hS.trav.emb) ?_)
  exact ray_chart (hS.trav.emb.cht.comp cht_exchange) (Emb.id.cht.comp cht_exchange) (trav_far hS.trav) p.side.opp

/-- **One pass and the reference germs, null sets.** -/
theorem one_null (hk : ordinary k) (hv : v.valid) {G : Set (Curve × Curve)} (hG : Tl (two stubSeq stubSeq) G)
    (h0 : (refI k s v.bottom).prod (refT k s v.top) G = 0) :
    ∀ᵐ h ∂(passWord k s v).field k, ((upPass k s v h).arc, (upPass k s v h).arc.rev) ∉ G := by
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  have i1 := refI_prob (s := s) hk.1 v.bottom
  have i2 := refT_prob (s := s) hk.1 v.top
  obtain ⟨E, hE, hE0, hEs⟩ := ref_slice hG h0
  have hreg := ae_regular' (P := (passWord k s v).field k) (s := s) (Y := fun _ : HField => ()) (U := fun _ => v)
    (H := id) hk (Eventually.of_forall fun _ => hv) (first hk hv)
  have hz : ∀ᵐ h ∂(passWord k s v).field k, (passWord k s v).ready →
      (smp k (passWord k s v, h)).path.finish = pole →
      ((smp k (passWord k s v, h)).path, (smp k (passWord k s v, h)).path.rev) ∉ G := by
    by_cases hr : (passWord k s v).ready
    · have hb := (N8_4Fin.pw_ready hk s hv).1 hr
      by_cases ht : 0 < v.top
      · exact (smp_ae hk hr (two_null hk s hv hb ht hG h0)).mono fun h hh _ => hh
      · have h1 : ∀ᵐ c ∂chordal k (passWord k s v), c.finish ≠ pole := by
          rw [passWord_gw k s hv]; exact dies hk (opp_avoid k s) hv hb (not_lt.1 ht)
        exact (smp_ae hk hr h1).mono fun h hh _ h2 => absurd h2 hh
    · exact Eventually.of_forall fun h h1 => absurd h1 hr
  filter_upwards [hreg, fst_null hk hv hE hE0, hz, ae_all_iff.2 fun n => last_good (s := s) hk hv hG n,
    ae_all_iff.2 fun n => (ind_all (P := (passWord k s v).field k) (s := s) (Y := fun _ : HField => ())
      (U := fun _ => v) (H := id) hk (Eventually.of_forall fun _ => hv) (first hk hv) n).fit hk]
    with h hR hf hz hl hfit hm
  set p := upPass k s v h with hpd
  have hR : Regular p := hR
  have hu : p.data.valid := hv
  obtain ⟨n, h1, h2⟩ := exists_end (p := p) hk hu hR
  have hl := hl n h1
  have hstart := arc_start (p := p) hk hu hR h1 h2
  have hend := arc_end (p := p) hk hu hR h1 h2
  have hfin := last_piece (p := p) hk hu hR h1 h2
  have hslice : ∀ c, Rel stubSeq p.arc c → c ∉ E := fun c hc h3 => by
    refine hf ((hE.inv ?_).1 h3)
    exact flt_st.trans hc.symm hstart
  by_cases hr : (p.cursor n).w.ready
  · have e : pieceOf p.k p.side (p.cursor n) = (smp k ((p.cursor n).w, (p.cursor n).h)).path := by
      unfold smp
      rw [ite_eq_left hr]
      exact ite_eq_left hr
    rw [e] at hend hfin
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine hz hr hfin ((hG.inv ((rel_two flt_st flt_st).2 ⟨?_, ?_⟩)).1 hm)
      · rw [show fstPiece p = pieceOf p.k p.side (p.cursor 0) from rfl, e] at hstart
        exact hstart
      · rw [show (p.cursor 0).chart = id from rfl, N61_1.map_id_curve] at hend
        exact hend
    · obtain ⟨h3, h4⟩ := hfit n h1 hr
      exact hl (arc_ready (p := p) hk hu hR hn h1 h2 hr hG
        ((hEs _).1 (hslice _ (arc_past (p := p) hk hu hR hn h1 h2))) hm (obs_self n h) h3 ⟨h4.simple, h4.walk.sub⟩)
  · exact arc_idle (p := p) hk hu hR h1 h2 hr (hG.fibre p.arc) ((hEs _).1 (hslice p.arc (Rel.refl _))) hm

/-- The arc of a pass. -/
theorem arc_aem (hk : ordinary k) (s : Side) (hv : v.valid) :
    AEMeasurable (fun h => (upPass k s v h).arc) ((passWord k s v).field k) :=
  measurable_fst.comp_aemeasurable (N8_1Fin.dbl_of (base k hk s v hv)).meas

/-- **The germs of one pass.** -/
theorem one_tt (hk : ordinary k) (hv : v.valid) :
    TT (two stubSeq stubSeq) (((passWord k s v).field k).map fun h => ((upPass k s v h).arc, (upPass k s v h).arc.rev))
      ((refI k s v.bottom).prod (refT k s v.top)) := by
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := N7_1F.isProb_word k _
  have i1 := refI_prob (s := s) hk.1 v.bottom
  have i2 := refT_prob (s := s) hk.1 v.top
  have hm : AEMeasurable (fun h => ((upPass k s v h).arc, (upPass k s v h).arc.rev)) ((passWord k s v).field k) :=
    measurable_ends.comp_aemeasurable (arc_aem hk s hv)
  have := (Measure.isProbabilityMeasure_map_iff hm).2 hp
  have h1 : TT (two stubSeq stubSeq) ((refI k s v.bottom).prod (refT k s v.top))
      ((refI k s v.bottom).prod (refT k s v.top)) :=
    TT.prod flt_st flt_st (refI_tt hk.1 _) (by
      have h2 := (refI_tt (s := s.opp) hk.1 v.top).map flt_st flt_st measurable_exch.aemeasurable
        measurable_exch.aemeasurable (S := SC) (ae_add_measure_iff.2 ⟨refI_sc hk _, refI_sc hk _⟩)
        fun x hx y hy hr => sc_rel cht_exchange hx hy hr
      exact h2)
  refine (TT.of_null (flt_st.two flt_st) (fun B hB => (h1.2.2 B hB).2) fun B hB h0 => ?_).symm
  rw [Measure.map_apply_of_aemeasurable hm (hB.measurable (flt_st.two flt_st))]
  have h3 := one_null hk hv hB h0
  exact measure_mono_null (fun h hh => not_not.2 hh) h3

end IGBlueprint.Lib.N12_1Fin
