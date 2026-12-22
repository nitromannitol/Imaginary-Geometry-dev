import IGBlueprint.Lib.N10_7FinTop

/-!
# Node 10.7: success on the good states
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.StrongMarkov (rpathAt cutM)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)

variable {r : SideRun} {e : End} {h : HField} {N : ℕ} {L d : ℝ}

theorem succ_zero (H : StG r e h N L) (hd : Real.exp (-d) ≤ lo N L) (h0 : e.displacement r.u = 0)
    (T : TailPlan) (m : ℕ) (ε : ℝ) (c : Leg → Curve) : T.success r e m d ε (h, c) := by
  refine ⟨run_trans H.ok H.end_ hd, ?_⟩
  rw [ite_eq_left h0]
  exact run_neutral H.ok H.end_ hd h0

/-- **The sample of the piece that starts at the tested end.** -/
theorem succ_aw (H : StG r e h N L) (hd0 : 0 < d) (hd : Real.exp (-(d / 2)) ≤ lo N L) {b' : ℝ}
    (hb : Real.exp (-d) ≤ b') (h0 : 0 < e.displacement r.u) (T : TailPlan) {m : ℕ} (hm : 0 < m) (ε : ℝ)
    {c : Leg → Curve} (hc : OutGood (psg r h (aw e)) (Oc r e h (aw e)) b' (c (aw e, 0))) :
    T.success r e m d ε (h, c) := by
  have hd' : Real.exp (-d) ≤ lo N L := (Real.exp_le_exp.2 (by linarith)).trans hd
  have haw : Leg.away (aw e, 0) e := (away_iff _ _).2 rfl
  obtain ⟨hs, -⟩ := active_aw H.ok H.end_ hd' h0
  refine ⟨run_trans H.ok H.end_ hd', ?_⟩
  rw [ite_eq_right h0.ne']
  refine ⟨(aw e, 0), hm, run_single_aw H.ok H.end_ hd' h0, ⟨hs, Or.inl haw⟩, scene_aw H.ok H.end_ hd h0 T ε, ?_⟩
  show SameEndVisits _ _ (if Leg.away (aw e, 0) e then _ else _)
  rw [ite_eq_left haw]
  obtain ⟨c1, c2, ρ, hρ, c3, c4, c5⟩ := hc
  have h1 := (stoch_iff H.ok _ _).1 hs
  have hp := N12_1Fin.piece_walk (H.ok.ord (aw e)) (H.ok.val _) (H.ok.reg _) h1.1
  have hpc : pieceOf (psg r h (aw e)).k (psg r h (aw e)).side ((psg r h (aw e)).cursor 0) = pth (psg r h (aw e)) 0 := by
    unfold pieceOf; rw [ite_eq_left h1.2]; rfl
  have h6 := piece_rel (H.ok.ord (aw e)) (H.ok.val _) (H.ok.reg _) h1.1
  rw [hpc] at hp h6
  have hF := (H.ok.frame_cht (aw e)).cont
  have hid : ((psg r h (aw e)).cursor 0).chart = id := rfl
  have h7 : r.activeOut h (aw e, 0) e = (pth (psg r h (aw e)) 0).map (r.frame h (aw e, 0)) := by
    unfold SideRun.activeOut
    rw [ite_eq_left haw]
    show (((psg r h (aw e)).cursor (0 + 1)).past.after ((psg r h (aw e)).cursor 0).past).map (r.frame h (aw e, 0)) = _
    rw [h6, N17_2Chart.map_map compact_half compact_half hp.1.sub (by rw [hid]; exact continuousOn_id)
      (by rw [hid]; exact mapsTo_id _) hF, hid]
    rfl
  have h8 : (c (aw e, 0)).map (T.chart r e (aw e, 0) h) = (c (aw e, 0)).map (r.frame h (aw e, 0)) := by
    refine N17_2Chart.map_congr c2 fun x hx => ?_
    show (if x ∈ closure half then (if Leg.away (aw e, 0) e then r.launchMap h (aw e, 0) else _ : SphereMap) x
      else pole) = _
    rw [ite_eq_left hx, ite_eq_left haw]
    rfl
  rw [h7]
  show SameEndVisits _ _ ((c (aw e, 0)).map (T.chart r e (aw e, 0) h))
  rw [h8]
  have key : ∀ γ : Curve, γ.trace ⊆ closure half → γ ∉ Esc (Oc r e h (aw e)) ρ b' →
      ∀ u ∈ Icc (γ.firstTime (N8_2Fin.outB ρ)) 1, r.frame h (aw e, 0) (γ.run u) ∉ e.near d := by
    intro γ hγ hE u hu hn
    refine hE (Or.inr ⟨u, hu, ?_⟩)
    have h9 : γ.run u ∈ closure half := hγ ⟨u, ⟨(N2_9.firstTime_nonneg _ _).trans hu.1, hu.2⟩, rfl⟩
    have h10 : Oc r e h (aw e) (γ.run u) = outc r e h (aw e) (γ.run u) := outF_out H.ok (aw e) h9
    rw [h10]
    exact near_out hb hn
  exact same_first hp.2 hp.1.sub c1 c2 hF (H.ok.frame_cht _).inj c3 (key _ hp.1.sub c4) (key _ c2 c5)

/-- The levels of the cuts. -/
def rl (L : ℝ) (n : ℕ) : ℝ := lev (rho L) L (32 * n + 28)

/-- **The sample of the piece that ends at the tested end.** -/
theorem succ_in (H : StG r e h N L) (hL : 0 ≤ L) (hd0 : 0 < d) (hd : Real.exp (-(d / 2)) ≤ lo N L)
    (h0 : e.displacement r.u < 0) {ε : ℝ} (hε : 0 < ε) {j m : ℕ} (hm : N < m) {q : Par} (hs : q.s = r.s)
    (hf : q.f = f0 r e) (he : q.e = e) (hon : q.on) (hR : q.R = Rv L) (hqε : q.ε = ε) (hj : q.j = j)
    (hr : q.rr = rl L) {c : Leg → Curve}
    (hc : ∀ n ≤ N, Act (psg r h (!aw e)) n → (stg (psg r h (!aw e)) n).life = ⊤ →
      InGood (psg r h (!aw e)) (Oc r e h (!aw e)) (Rv L) (rl L n) (Real.exp (-L) * rl L n) ε j n (c (!aw e, n))) :
    (q.plan r).success r e m d ε (h, c) := by
  have hd' : Real.exp (-d) ≤ lo N L := (Real.exp_le_exp.2 (by linarith)).trans hd
  have hna : ∀ n, ¬ Leg.away (!aw e, n) e := fun n h => absurd ((away_iff _ _).1 h) (by simp)
  obtain ⟨n, hn, a0, a1, hl, hst, -⟩ := active_in H.ok H.end_ hd' h0
  have hact := (stoch_iff H.ok _ _).1 hst
  obtain ⟨-, -, hg⟩ := H.ins n hn a0
  obtain ⟨c1, c2, c3⟩ := hc n hn hact hl
  set p := psg r h (!aw e) with hp
  have hsw : ((!aw e, n) : Leg) = (!aw e, n) := rfl
  have hgo := (go_iff (q := q) hs hf he hon h n).2 (by rw [hR, hr]; exact hg)
  have hsc : (q.plan r).scale (!aw e, n) h = bsel p.side (Rv L) (rl L n) (Oc r e h (!aw e) ∘ (p.cursor n).chart)
      (p.cursor n).w := by
    have := sc_eq (q := q) (n := n) hs hf h hgo
    rw [hR, hr] at this
    exact this
  have hcut : (q.plan r).cut (!aw e, n) h = gst (bsel p.side (Rv L) (rl L n)
      (Oc r e h (!aw e) ∘ (p.cursor n).chart) (p.cursor n).w) ε (Rv L) j := by
    have h2 : (q.plan r).scale (!aw e, n) h = q.sc (!aw e, n) (r.pre (!aw e, n) h) := rfl
    show q.ct (!aw e, n) (r.pre (!aw e, n) h) = _
    unfold Par.ct
    rw [ite_eq_left hgo, ← h2, hsc, hqε, hR, hj]
  have hT := (st_all (H.ok.ord (!aw e)) (H.ok.val _) (H.ok.reg _) n a0).1.trav
  obtain ⟨f1, f2⟩ := first_find hg
  have hlv : lo N L ≤ Real.exp (-L) * rl L n := by
    have h1 : Real.exp (-L) * rl L n = lev (1 / 2) L (9 + (32 * n + 28) + 1) := by
      rw [← lev_add, ← lev_add, one_mul]; rfl
    rw [h1]
    refine lev_anti (by norm_num) hL ?_
    have : (n : ℝ) ≤ N := Nat.cast_le.2 hn
    linarith
  have hlv2 : lo N L ≤ rl L n := hlv.trans (mul_le_of_le_one_left (lev_pos (lev_pos (by norm_num) _ _) _ _).le
    (Real.exp_le_one_iff.2 (by linarith)))
  obtain ⟨g1, g2, g3⟩ := scene_in H.ok H.end_ hd hd' h0 a0 a1 (q.plan r) (bsel_pos _ _ _ _ _) hε (Rv_two L)
    hcut hsc (fun x hx => by
      rw [← outF_out H.ok (!aw e) (hT.emb.maps (realPt_mem _))]
      refine notMem_mono hlv2 (f1.1.2 x ?_)
      rw [← f2]; exact hx) c1 (fun z hz => by
      have hz' : z ∈ closure half := by
        have hw := N12_1Fin.piece_walk (H.ok.ord (!aw e)) (H.ok.val _) (H.ok.reg _) a0
        have hpc : pieceOf p.k p.side (p.cursor n) = (stg p n).path := by
          unfold pieceOf; rw [ite_eq_left hact.2]; rfl
        rw [hpc] at hw
        rw [cutM_eq c1.1] at hz
        exact hw.1.sub (cut_sub (gst_valid _ _ _ _) _ (ES_spec (gst_valid _ _ _ _) c1).2.1 hz)
      rw [← outF_out H.ok (!aw e) (hT.emb.maps hz')]
      exact notMem_mono hlv (c3 z hz))
  refine ⟨run_trans H.ok H.end_ hd', ?_⟩
  rw [ite_eq_right h0.ne]
  refine ⟨(!aw e, n), hn.trans_lt hm, run_single_in H.ok H.end_ hd' h0 a0 a1, g1, g2, ?_⟩
  show SameEndVisits _ _ (if Leg.away (!aw e, n) e then _ else _)
  rw [ite_eq_right (hna n)]
  show SameEndVisits _ _ ((c (!aw e, n)).map _).rev
  rw [c2]
  exact g3

end IGBlueprint.Lib.N10_7Fin
