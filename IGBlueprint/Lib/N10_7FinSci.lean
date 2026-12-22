import IGBlueprint.Lib.N10_7FinScn

/-!
# Node 10.7: the scene of a cut piece that ends at the tested end
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.StrongMarkov (GoodSt rpathAt cutM rpathAt_congr cl)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange)

variable {r : SideRun} {e : End} {h : HField} {N₀ : ℕ} {lo : ℝ}

/-- The two sides after a high cut. -/
theorem cut_sides (H : RunOK r e h) {b : Bool} {m : ℕ} (h0 : ((psg r h b).cursor m).done = false)
    {lo : ℝ} {tp : ℝ} (hp : Pos (psg r h b) m tp)
    (htp : ∀ x, 0 ≤ x → x ≤ tp → outc r e h b (realPt ((psg r h b).side.sign * x)) ∉ lowC lo)
    (hpast : PastHigh (psg r h b) (outc r e h b) lo m)
    {a : Stage} (ha : a ∈ GoodSt) (hoff : Disjoint a.path.trace (psg r h b).side.opp.physicalRay)
    {t : ℝ≥0} (ht : 0 < t) {W : ℝ}
    (hbank : ∀ x ∈ Icc 0 W, outc r e h b (((psg r h b).cursor m).chart
      (realPt ((psg r h b).side.sign * x))) ∉ lowC lo)
    (hin : (a.segment t).trace ⊆ lowC W)
    (hhigh : ∀ q ∈ (a.segment t).trace, outc r e h b (((psg r h b).cursor m).chart q) ∉ lowC lo)
    {q : Sph} (hq : outc r e h b q ∈ lowC lo) :
    (q ∈ (((psg r h b).cursor m).chart ∘ a.zipChart t) '' Rim (psg r h b).side ↔ q ∈ Rim (psg r h b).side) ∧
    (q ∈ (((psg r h b).cursor m).chart ∘ a.zipChart t) '' Rim (psg r h b).side.opp ↔
      q ∈ Rim (psg r h b).side.opp) := by
  set p := psg r h b with hpd
  have hT := (st_all (H.ord b) (H.val b) (H.reg b) m h0).1.trav
  have hsub : (a.segment t).trace ⊆ a.path.trace := by
    have hl : 0 < a.life := by rw [ha.2.1]; exact ENNReal.zero_lt_top
    have hI : cl a t ∈ unitInterval := StrongMarkov.phr_mem _ _
    rw [seg_part (GoodSt.gst ha) hl t, N15_1.trace_part _ le_rfl hI.1 hI.2]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, ⟨hv.1, hv.2.trans hI.2⟩, rfl⟩
  constructor
  · constructor
    · rintro ⟨z, hz, rfl⟩
      rcases zip_rim ha ht p.side hz with h2 | h2
      · exact absurd hq (hhigh _ h2)
      · exact hT.rim h2
    · intro hqR
      obtain ⟨g, g1, g2, g3, g4⟩ := order_onto hT
      have hg0 : g 0 = tp := by
        have h2 := g1 0 le_rfl
        rw [mul_zero, realPt_zero, hp.tip] at h2
        have h3 : p.side.sign * tp = p.side.sign * g 0 := N7_3Fin.realPt_inj h2
        rw [← sgn p.side tp, h3, sgn]
      rcases rim_cases hqR with rfl | ⟨x, hx, rfl⟩
      · refine ⟨pole, Or.inr (Or.inl rfl), ?_⟩
        show (p.cursor m).chart (a.zipChart t pole) = _
        rw [(zip_ends ha ht).2, hT.emb.inf]
      · have e2 : x = p.side.sign * (p.side.sign * x) := (sgn _ _).symm
        rw [e2] at hq ⊢
        have h3 : tp ≤ p.side.sign * x := by
          by_contra h3
          exact htp _ hx (not_le.1 h3).le hq
        obtain ⟨y, hy, hgy⟩ := g4 _ (hg0.le.trans h3)
        have h4 : (p.cursor m).chart (realPt (p.side.sign * y)) = realPt (p.side.sign * (p.side.sign * x)) := by
          rw [g1 y hy, hgy]
        have h5 : W < y := by
          by_contra h5
          exact hbank y ⟨hy, not_lt.1 h5⟩ (by rw [h4]; exact hq)
        have hW : 0 ≤ W := by
          have h6 := hin (zip_ends ha ht).1
          obtain ⟨w, hw, -⟩ := h6
          exact (norm_nonneg w).trans (mem_closedBall_zero_iff.1 hw)
        obtain ⟨z, hz, h6⟩ := rim_zip ha ht p.side (hW.trans_lt h5) (fun x' hx' h7 => by
          have := (real_low (s := p.side) (hW.trans (h5.le.trans hx'))).1 (hin h7)
          linarith)
        exact ⟨z, hz, by show (p.cursor m).chart (a.zipChart t z) = _; rw [h6, h4]⟩
  · constructor
    · rintro ⟨z, hz, rfl⟩
      rcases zip_rim ha ht p.side.opp hz with h2 | h2
      · exact absurd hq (hhigh _ h2)
      · rcases h2 with h2 | h2 | h2
        · exact absurd hq (hhigh _ (by
            show a.zipChart t z ∈ _
            rw [h2, mem_seg ha.1]
            exact ⟨0, bot_le, by rw [ha.1.1.1]⟩))
        · refine Or.inr (Or.inl ?_)
          show (p.cursor m).chart (a.zipChart t z) = _
          rw [h2, hT.emb.inf]
        · have h3 : (p.cursor m).chart (a.zipChart t z) ∈ (p.cursor m).chart '' shut p.side := by
            obtain ⟨y, hy, h4⟩ := h2
            refine ⟨_, ⟨y, ?_, rfl⟩, by rw [← h4]⟩
            have h5 : 0 < p.side.opp.sign * y := hy
            rw [sign_opp] at h5
            show p.side.sign * y ≤ 0
            linarith
          rw [hT.left] at h3
          rcases h3 with h3 | h3
          · exact Or.inr (Or.inr h3)
          · exact absurd hq (hpast _ h3)
    · intro hqR
      rcases hqR with rfl | rfl | hqR
      · refine absurd hq (hpast _ ?_)
        rw [← hT.walk.start]; exact start_mem _
      · refine ⟨pole, Or.inr (Or.inl rfl), ?_⟩
        show (p.cursor m).chart (a.zipChart t pole) = _
        rw [(zip_ends ha ht).2, hT.emb.inf]
      · have h3 : q ∈ (p.cursor m).chart '' shut p.side := by rw [hT.left]; exact Or.inl hqR
        obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := h3
        have hy : p.side.sign * y ≤ 0 := hy
        rcases hy.lt_or_eq with h4 | h4
        · have h5 : 0 < p.side.opp.sign * y := by rw [sign_opp]; linarith
          obtain ⟨z, hz, h6⟩ := rim_zip ha ht p.side.opp h5 (fun x' hx' h7 =>
            disjoint_left.1 hoff (hsub h7) ⟨_, by
              show 0 < p.side.opp.sign * (p.side.opp.sign * x')
              rw [sgn]; exact h5.trans_le hx', rfl⟩)
          rw [sgn] at h6
          exact ⟨z, hz, by show (p.cursor m).chart (a.zipChart t z) = _; rw [h6]⟩
        · have h5 : y = 0 := (mul_eq_zero.1 h4).resolve_left (sign_ne _)
          refine absurd hq (hpast _ ?_)
          rw [h5, realPt_zero, ← hT.tip]; exact finish_mem _

theorem stage_eq (r : SideRun) (h : HField) (b : Bool) (m : ℕ) : r.stage h (b, m) = stg (psg r h b) m := by
  cases b <;> rfl

/-- **The scene of a cut piece that ends at the tested end.** -/
theorem scene_in (H : RunOK r e h) (E : EndSt r e h N₀ lo) {d : ℝ} (hlo : Real.exp (-(d / 2)) ≤ lo)
    (hlo' : Real.exp (-d) ≤ lo) (hd : e.displacement r.u < 0) {m : ℕ}
    (h0 : ((psg r h (!aw e)).cursor m).done = false) (h1 : ((psg r h (!aw e)).cursor (m + 1)).done = true)
    (T : TailPlan) {β ε R : ℝ} {j : ℕ} (hβ : 0 < β) (hε : 0 < ε) (hR : 2 ≤ R)
    (hcut : T.cut (!aw e, m) h = gst β ε R j) (hsc : T.scale (!aw e, m) h = β)
    (hbank : ∀ x ∈ Icc 0 (Real.exp 1 * R * β), outc r e h (!aw e) (((psg r h (!aw e)).cursor m).chart
      (realPt ((psg r h (!aw e)).side.sign * x))) ∉ lowC lo)
    (ha : stg (psg r h (!aw e)) m ∈ ES (gst β ε R j))
    (hhigh : ∀ q ∈ (cutM (gst β ε R j) (stg (psg r h (!aw e)) m)).trace,
      outc r e h (!aw e) (((psg r h (!aw e)).cursor m).chart q) ∉ lowC lo) :
    T.available r e (!aw e, m) h ∧ T.scene r e (!aw e, m) h d ε ∧
      SameEndVisits (e.near d) (r.activeOut h (!aw e, m) e)
        ((rpathAt W0 (Tm (gst β ε R j)) (stg (psg r h (!aw e)) m)).map (T.chart r e (!aw e, m) h)).rev := by
  obtain ⟨m', -, h0', h1', hl, hst, -⟩ := active_in H E hlo' hd
  have e1 : m' = m := by
    have := (length_eq h0' h1').symm.trans (length_eq h0 h1); omega
  subst e1
  set p := psg r h (!aw e) with hpd
  set a := stg p m' with had
  set S := gst β ε R j with hS
  have hrd : (p.cursor m').w.ready := hst.2
  have hfit := H.reg (!aw e) m' h0 hrd
  have haG : a ∈ GoodSt := ⟨hfit.gen, hl, Gd.cont ha.1, hfit.zero⟩
  obtain ⟨ht0, hgp⟩ := gst_good ha
  obtain ⟨c1, c2, c3⟩ := gst_cut hβ ha
  have hseg : a.segment (Tm S a) = cutM S a := by
    rw [(ES_spec (gst_valid _ _ _ _) ha).2.2.1, cutM_eq ha.1]
  have hT := (st_all (H.ord _) (H.val _) (H.reg _) m' h0).1.trav
  have hna : ¬ Leg.away (!aw e, m') e := fun h => absurd ((away_iff _ _).1 h) (by simp)
  have hZ := zp_stage (GoodSt.gst haG) ht0 (by rw [haG.2.1]; exact ENNReal.coe_lt_top)
  set Z := a.zipChart (Tm S a) with hZd
  have hst2 : r.stage h (!aw e, m') = a := stage_eq _ _ _ _
  have hf : EqOn (T.chart r e (!aw e, m') h) (r.frame h (!aw e, 0) ∘ ((p.cursor m').chart ∘ Z))
      (closure half) := fun q hq => by
    show (if q ∈ closure half then (if Leg.away (!aw e, m') e then r.launchMap h (!aw e, m') else
      r.launchMap h (!aw e, m') ∘ (r.stage h (!aw e, m')).zipChart
        ((T.cut (!aw e, m') h).time (r.stage h (!aw e, m')))) q else pole) = _
    rw [ite_eq_left hq, ite_eq_right hna, hst2, hcut, c1]
    rfl
  obtain ⟨h2, t, h3, h4⟩ := E.past m' h0
  have hin : (a.segment (Tm S a)).trace ⊆ lowC (Real.exp 1 * R * β) := by
    rw [hseg]
    refine (cut_low hβ ha).trans (lowC_mono (mul_le_mul_of_nonneg_right ?_ hβ.le))
    exact le_mul_of_one_le_left (by linarith) (Real.one_le_exp zero_le_one)
  have hhigh' : ∀ q ∈ (a.segment (Tm S a)).trace, outc r e h (!aw e) ((p.cursor m').chart q) ∉ lowC lo := by
    rw [hseg]; exact hhigh
  have hsides := fun q (hq : outc r e h (!aw e) q ∈ lowC lo) =>
    cut_sides H h0 h3 h4 h2 haG hfit.off ht0 hbank hin hhigh' hq
  have hsc2 := scene_sides (n := m') H E hlo (fun h => absurd h (by cases e <;> simp [aw])) (fun _ => hd) hf
    (fun q hq => (hsides q hq).1) (fun q hq => (hsides q hq).2)
  have hG : Cht (r.frame h (!aw e, 0) ∘ (p.cursor m').chart) := (H.frame_cht _).comp hT.emb.cht
  have hzp : Zp (r.frame h (!aw e, 0) ∘ ((p.cursor m').chart ∘ Z)) := 
    N10_4Fin.zp_comp (Φ := r.frame h (!aw e, 0) ∘ (p.cursor m').chart) hG hZ.1
  have hv0 : T.chart r e (!aw e, m') h (pt 0) = r.frame h (!aw e, 0) ((p.cursor m').chart (Z (pt 0))) :=
    hf (rim_sub .left (Or.inl rfl))
  have hvp : T.chart r e (!aw e, m') h pole = r.frame h (!aw e, 0) pole := by
    rw [hf N17_2Chart.pole_mem]
    show r.frame h (!aw e, 0) ((p.cursor m').chart (Z pole)) = _
    rw [hZ.2.2.1, hT.emb.inf]
  obtain ⟨-, -, h5⟩ := frame_out H
  refine ⟨⟨hst, Or.inr ?_⟩, ⟨⟨_, image_subset_iff.2 hzp.up, ?_⟩, hsc2.1, hsc2.2, ?_⟩, ?_⟩
  · rw [hst2, hcut]; exact c2.1
  · have := chord_congr (zp_chord hzp) hf
    rw [hv0, hf N17_2Chart.pole_mem]
    exact this
  · rw [ite_eq_right hna]
    refine ⟨?_, fun h6 => ?_, ?_⟩
    · show low _ (e.turn _)
      rw [hvp]; exact Or.inl h5
    · rw [hv0] at h6
      exact hhigh' _ (zip_ends haG ht0).1 (near_out hlo h6)
    · show comparableGaps ε (T.gaps r e (!aw e, m') h).1 (T.gaps r e (!aw e, m') h).2
      have h7 : T.gaps r e (!aw e, m') h = (sI W0 β (Tm S a) a).2 := by
        unfold TailPlan.gaps
        rw [ite_eq_right hna, hst2, hcut, hsc, c3]
      rw [h7]
      exact gaps_cut hε (mul_pos hβ (Real.sqrt_pos.2 (by linarith))) hgp
  · have hw := N12_1Fin.piece_walk (H.ord (!aw e)) (H.val _) (H.reg _) h0
    have hpc : pieceOf p.k p.side (p.cursor m') = a.path := by
      unfold pieceOf; rw [ite_eq_left hrd]; rfl
    have h6 := piece_rel (H.ord (!aw e)) (H.val _) (H.reg _) h0
    rw [hpc] at hw h6
    have h7 : r.activeOut h (!aw e, m') e = (a.path.map (r.frame h (!aw e, 0) ∘ (p.cursor m').chart)).rev := by
      unfold SideRun.activeOut
      rw [ite_eq_right hna]
      show (((p.cursor (m' + 1)).past.after (p.cursor m').past).map (r.frame h (!aw e, 0))).rev = _
      rw [h6, N17_2Chart.map_map compact_half compact_half hw.1.sub hT.emb.cont hT.emb.maps
        (H.frame_cht _).cont]
    have h8 := (rest_part haG hw.2 ht0).1
    rw [h7, rpathAt_congr W0 (T' := fun _ => Tm S a) rfl, N17_2Chart.map_congr h8 hf]
    refine same_rest haG hw.2 ht0 hG fun q hq hn => ?_
    exact hhigh' q hq (near_out hlo' hn)

end IGBlueprint.Lib.N10_7Fin
