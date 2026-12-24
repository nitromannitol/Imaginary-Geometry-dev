import IGBlueprint.Lib.N11_4ShbFin
import IGBlueprint.Lib.N11_4ShjDed
import IGBlueprint.Lib.N11_4ShjLaw
import IGBlueprint.Lib.N11_4SglTop
import IGBlueprint.Lib.N11_4RflPath
import IGBlueprint.Lib.N4_5D

/-! # Node 11.4, the middle of a walk: `FineStep`

`stroke_of`: when the walk goes on after the path with a stage of the domain (`Nxt`), a `Cut` with which it begins is a `Stroke`: it ends at the first dead point of
the flank, so not after the stage. `fineStep`: this is so for almost every walk. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt Stroke wal ded wnd)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under runs_st)
open IGBlueprint.Lib.N7_3Fin (map_facts trace_join start_mem finish_mem)
open IGBlueprint.Lib.N11_4Sgl (Nice ae_nice)
open IGBlueprint.Lib.N11_4Strokes (upLaw)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {Dm B : ℝ} {n : ℕ} {u : Curve × Curve} {m σ C : Curve} {z : Pt} {e : Stage}

theorem inner_ne {q : Sph} (hs : σ.Simple) (hq : q ∈ σ.openTrace) : q ∈ σ.trace ∧ q ≠ σ.start ∧ q ≠ σ.finish := by
  obtain ⟨s, hs', rfl⟩ := hq
  have sI : s ∈ unitInterval := ⟨hs'.1.le, hs'.2.le⟩
  exact ⟨⟨s, sI, rfl⟩, fun h => hs'.1.ne' (hs sI ⟨le_rfl, zero_le_one⟩ h), fun h => hs'.2.ne (hs sI ⟨zero_le_one, le_rfl⟩ h)⟩

/-- **A cut of a walk which goes on with a stage is a stroke.** -/
theorem stroke_of (T : N11_4Sch.Site Φ Dm) (S : Spot Φ n B x y w φ) (hC : C.Simple) (hCf : C.finish = φ pole) (L : Live Φ w φ x y u m z) (K : Cut Φ x y u m σ)
    (hp : (way u (m.join σ)).Prefix C) (N : Nxt (sd Φ) w φ C (way u m) z.d e) : Stroke Φ z σ := by
  have b := S.bd.bed
  have hx := S.mid.1
  obtain ⟨e1, e2, e3, e4⟩ := L.env
  have tip := live_tip T b L
  have fin := way_fin T.geo L.way L.link
  have eP : z.P = way u m := by
    unfold Pt.P; rw [tip, e3, e4, ← fin, N11_4Ssn.thr_finish L.way.simple]
  have eP' : (way u m).through {m.finish} = way u m := by rw [← fin, N11_4Ssn.thr_finish L.way.simple]
  have j1 : m.finish = σ.start := K.start.symm
  have j2 : (u.2.join u.1).finish = m.start := by
    have h1 := front_path T.geo (way u m)
    rw [L.way.front] at h1
    rw [h1.1, ← h1.2, L.link]
  have ew : way u (m.join σ) = (way u m).join σ := (N8_2Arc.join_assoc j2 j1).symm
  have l1 : (way u m).finish = σ.start := fin.trans j1
  rw [ew] at hp
  -- the end of the walk is not on the stroke
  have goal : φ pole = Φ.b.turn (pt 0) := (lane_of hx b).goal
  have gn : φ pole ∉ σ.trace := fun h => by
    rcases K.stop with ⟨h1, h2, -, -⟩ | ⟨-, -, -, h2⟩
    · have hm : C.finish ∈ ((way u m).join σ).trace := by rw [hCf, trace_join l1]; exact Or.inr h
      obtain ⟨t, ht, e⟩ := hp
      have h3 : t = 1 := by
        rw [← e, N15_1.trace_part C le_rfl ht.1 ht.2] at hm
        obtain ⟨r, hr, h4⟩ := hm
        have h5 : r = 1 := hC ⟨hr.1, hr.2.trans ht.2⟩ ⟨zero_le_one, le_rfl⟩ h4
        exact le_antisymm ht.2 (h5 ▸ hr.2)
      rw [h3, N1_1.part_zero_one] at e
      have h4 : σ.finish = φ pole := by rw [← hCf, e, join_finish l1]
      exact N11_4Shk.turn_gate T.geo h1 Φ.b (goal ▸ h4 ▸ h2)
    · exact disjoint_left.1 h2 h (goal ▸ N11_4Rfl.end_near _ _)
  have es : e.path.trace ⊆ closure half := N4_1.trace_path_subset N.fine.traced.generated
  have f := map_facts es N.cont
  have p0 : e.path.start = pt 0 := (N4_3Start.path_start N.fine.traced.generated).trans N7_3Fin.realPt_zero
  set X := e.path.map z.d.f with hX
  have l2 : (way u m).finish = X.start := by rw [f.1, p0, N.tip]
  -- the stroke is a beginning of the stage
  have key : σ.Prefix X := by
    rcases pre_total hp N.pre with h1 | h1
    · exact cancel l1 l2 h1
    have h2 := cancel l2 l1 h1
    rcases N.fin with h3 | ⟨r, r0, h3, h4⟩
    · exact cancel l1 l2 (h3 ▸ hp)
    · have h5 : X.finish = σ.finish := K.first ⟨pre_sub h2 (finish_mem _), Or.inr ⟨h3 ▸ wal_mem hx b r0.le,
        h3 ▸ (N11_4Shj.ded_fp T.hp S.bef hx S.bd r0).2 h4, fun h6 => start_ne N.pic (h6.trans (l1.symm.trans l2))⟩⟩
      rw [pre_last K.simple h2 h5]; exact pre_refl _
  obtain ⟨Q, hQ, hQσ⟩ := N11_4Shj.pull (N.cont.mono es) key
  have Qs : Q.trace ⊆ closure half := (pre_sub hQ).trans es
  have fQ := map_facts Qs N.cont
  have gen := N.fine.traced.generated
  -- the stage up to the end of the stroke
  have stage : ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ≥0∞) ≤ e.life ∧ (e.segment v).map z.d.f = σ := by
    by_cases h1 : Q.finish = e.path.finish
    · have h2 : σ = X := pre_last N.pic key (by rw [← hQσ, fQ.2.1, h1, f.2.1])
      have hl : e.life ≠ ⊤ := fun hl => gn (by
        have h3 := StrongMarkov.path_finish' gen hl
        rw [h2, ← N.inf, ← h3, ← f.2.1]; exact finish_mem _)
      refine ⟨e.life.toNNReal, ENNReal.toNNReal_pos N.fine.reg.pos.ne' hl, (ENNReal.coe_toNNReal hl).le, ?_⟩
      rw [← N11_4Shf.path_seg gen hl, h2]
    · obtain ⟨v, v0, v1, h2, -⟩ := N11_4Sgl.prefix_seg gen hQ (fun h2 => start_ne K.simple (by
        rw [← l1, l2, f.1, p0, ← h2, ← fQ.2.1, hQσ])) h1
      exact ⟨v, v0, v1.le, h2 ▸ hQσ⟩
  obtain ⟨v, v0, v1, hv⟩ := stage
  refine ⟨K.simple, K.start.trans tip.symm, ⟨e, v, N.fine, v0, v1, hv⟩, fun q hq => ?_, e1 ▸ K.mid, ?_, ?_, ?_, ?_,
    fun hz => by rcases L.mode with h | h <;> rw [h.1] at hz <;> cases hz⟩
  · obtain ⟨q1, q2, -⟩ := inner_ne K.simple hq
    have q1' := q1
    rw [← hQσ, fQ.2.2] at q1'
    obtain ⟨p, hp', rfl⟩ := q1'
    by_cases hh : p ∈ half
    · exact Or.inl ⟨p, hh, rfl⟩
    right
    rw [e2]
    rcases N.rim p (pre_sub hQ hp') hh (fun h => gn (N.inf ▸ h ▸ q1)) with h1 | ⟨r, r0, h1⟩
    · exact absurd (K.meet ⟨q1, eP'.symm ▸ h1⟩) q2
    · rw [h1]; exact wal_mem hx b r0.le
  · rw [eP]; exact eP' ▸ K.meet
  · rw [e2]; exact K.first
  · rw [e2, e3, e4]; exact K.sofar
  · rw [e2, e3, e4]; exact K.stop

/-- A walk meets the points of the flank in their order. -/
theorem arc_ord {t : Side} {r r' : ℝ} {P : Curve} (hs : C.Simple) (hc : halfChord C) (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half))
    (hP : P.Prefix (C.map φ)) (e : P.finish = fp t φ r) (h0 : 0 ≤ r) (h0' : 0 ≤ r') (h : fp t φ r' ∈ P.trace) : r' ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb, rfl⟩ := N11_4Shj.pull (cφ.mono hc.2.2) hP
  have bs : b.trace ⊆ closure half := (pre_sub hb).trans hc.2.2
  have fb := map_facts bs cφ
  obtain ⟨T, hT, rfl⟩ := hb
  have e1 := iφ (bs (finish_mem _)) (N7_3Fin.realPt_mem _) (fb.2.1.symm.trans e)
  rw [N1_1J.part_finish] at e1
  rw [fb.2.2] at h
  obtain ⟨p, hp, e2⟩ := h
  have e3 := iφ (bs hp) (N7_3Fin.realPt_mem _) e2
  rw [N15_1.trace_part C le_rfl hT.1 hT.2] at hp
  obtain ⟨s, hs', rfl⟩ := hp
  refine absurd (N4_5D.times_lt hs hc.1 hc.2.1 (N6_6Rec.rec_of_simple hs hc.1 hc.2.1 hc.2.2) hT ⟨hs'.1, hs'.2.trans hT.2⟩ e1 e3 ?_ ?_) (not_lt.2 hs'.2)
  · rw [N10_7Fin.abs_sgn, N10_7Fin.abs_sgn, abs_of_nonneg h0, abs_of_nonneg h0']; exact hlt
  · rw [show t.sign * r * (t.sign * r') = (t.sign * t.sign) * (r * r') by ring, N7_3Fin.sign_sq, one_mul]; exact mul_nonneg h0 h0'

/-- What almost every walk satisfies: it goes on after each state with a stage, and meets the points of the flank in their order. -/
structure Trail (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) (c : Curve) : Prop where
  simple : c.Simple
  fin : c.finish = φ pole
  nxt : ∀ u m z, Live Φ w φ x y u m z → (way u m).Prefix c → ∃ e, Nxt (sd Φ) w φ c (way u m) z.d e
  ord : ∀ (P : Curve) (r r' : ℝ), P.Prefix c → P.finish = fp (sd Φ) φ r → 0 ≤ r → 0 ≤ r' → fp (sd Φ) φ r' ∈ P.trace → r' ≤ r

/-- **Almost every walk.** -/
theorem trail_ae (T : N11_4Sch.Site Φ Dm) (S : Spot Φ n B x y w φ) : ∀ᵐ c ∂wlk Φ w φ, Trail Φ x y w φ c := by
  have b := S.bd.bed
  have hk := T.hk
  have hw := b.valid
  have hφ := b.cht
  have cφ : ContinuousOn φ (closure half) := (lane_of S.mid.1 b).chart.2
  have : IsProbabilityMeasure ((passWord Φ.k (sd Φ) w).field Φ.k) := N7_1F.isProb_word Φ.k _
  have hmeas := (N8_1Fin.dbl_of (N7_3Fin.base Φ.k hk (sd Φ) w hw)).meas
  have ma : AEMeasurable (fun h => (upPass Φ.k (sd Φ) w h).arc) ((passWord Φ.k (sd Φ) w).field Φ.k) := hmeas.fst
  have hup : upLaw Φ.k (sd Φ) w = ((passWord Φ.k (sd Φ) w).field Φ.k).map (fun h => (upPass Φ.k (sd Φ) w h).arc) := by
    unfold upLaw directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas]
    rfl
  have hsub : ∀ᵐ c ∂upLaw Φ.k (sd Φ) w, c.trace ⊆ closure half := by
    rw [hup]
    refine N11_4Strokes.ae_map_any ma ?_
    filter_upwards [ae_nice (t := sd Φ) hk hw] with h hN
    exact N11_4Sgl.arc_sub hN hk hw
  have : IsProbabilityMeasure (upLaw Φ.k (sd Φ) w) := by rw [hup]; exact (Measure.isProbabilityMeasure_map_iff ma).2 inferInstance
  have mm : AEMeasurable (fun c : Curve => c.map φ) (upLaw Φ.k (sd Φ) w) := N17_2Chart.aemeasurable_map isClosed_closure.isCompact cφ hsub
  obtain ⟨S', hP, hgood, -⟩ := N11_4Sge.h73 hk (sd Φ) w hw
  refine N11_4Strokes.ae_map_any mm ?_
  rw [hup]
  refine N11_4Strokes.ae_map_any ma ?_
  filter_upwards [hgood, ae_nice (t := sd Φ) hk hw] with h hg hN
  have hg := hg.1
  have I := N11_4Sdj.side1_of hg
  obtain ⟨-, hc, hs, -⟩ := hg
  refine ⟨N11_4Shl.simple_pic hs hc.2.2 cφ hφ.inj, (map_facts hc.2.2 cφ).2.1.trans (congrArg φ I.fin), fun u m z L hP => ?_,
    fun P r r' hP e h0 h0' h => arc_ord hs hc cφ hφ.inj hP e h0 h0' h⟩
  rcases L.mode with ⟨-, -, -, c, z', b', U⟩ | ⟨-, -, -, c, hc, hr, ep, ed⟩
  · exact nxt_under (Ψ := frs Φ) hk hw hφ hN U hP
  · rw [← ep] at hP ⊢
    rw [ed]
    exact nxt_launch hk hw hφ hN hc hr hP

theorem fine_ae (T : N11_4Sch.Site Φ Dm) (S : Spot Φ n B x y w φ) : ∀ᵐ c ∂wlk Φ w φ, ∀ m z σ, Live Φ w φ x y (Φ.front c) m z →
    Cut Φ x y (Φ.front c) m σ → (way (Φ.front c) (m.join σ)).Prefix c → Stroke Φ z σ := by
  filter_upwards [trail_ae T S] with c H m z σ L K hp
  have h1 := front_path T.geo (way (Φ.front c) m)
  rw [L.way.front] at h1
  obtain ⟨e, N⟩ := H.nxt _ m z L (StrongMarkov.prefix_trans (join_pre (by rw [h1.1, ← h1.2, L.link]) (N10_9Fin.prefix_join K.start.symm)) hp)
  exact stroke_of T S H.simple H.fin L K hp N

/-- **`FineStep`.** -/
theorem fineStep (i : Bool) (k : ℝ) (p : Profile) : FineStep i k p := fun _ _ _ _ _ =>
  Eventually.of_forall fun _ _ _ _ _ _ _ _ => ⟨(), 0, fun _ _ _ _ T _ _ _ _ S => fine_ae T S⟩

end IGBlueprint.Lib.N11_4Shb
