import IGBlueprint.Lib.N40_4FinDtm
import IGBlueprint.Lib.N40_4FinSdt
import IGBlueprint.Lib.N40_4FinSqt

/-!
# Node 40.4: the pieces of the own state are read from the ray

`ray_times`: rays with the same past have the same changes in the gap. `det_ray`: then the own states after the same number of pieces are
equal. `rec_times`: equal own records give equal times of the changes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_mid)
open IGBlueprint.Lib.N42_4Fin (Crs Gam Fair ins pnt cta time_inj live_step stg crs_of ck_mem ck_lt lt_ck sta)

variable {p : Seed} {u : StrictPlan} {l : Lens} {h h' : PlaneField} {d : Walls} {i j : ℕ} {T : ℕ → OwnTest} {S S' : ℝ} {q : ℝ}

/-- The lines of two rays with the same data. -/
theorem line_agr {d' : Walls} (B : Btw u p d h) (B' : Btw u p d' h') {s : ℝ} (A : Agr (run u p h).e (run u p h').e s) :
    ∀ V ∈ Icc (0 : ℝ) (at' s), lineArc (line u p h').pos V = lineArc (line u p h).pos V := by
  intro V hV
  rcases hV.1.eq_or_lt with h | h
  · rw [← h, lineArc_zero, lineArc_zero]
  · have h7 : V ∈ Ioo (0 : ℝ) 1 := ⟨h, hV.2.trans_lt (ck_mem s).2⟩
    have h8 : N29_5Fin.lt V ≤ s := by
      have := N29_5Fin.lt_strictMono.monotoneOn h7 (ck_mem s) hV.2
      rwa [lt_ck] at this
    rw [lineArc_mid h7, lineArc_mid h7, B.pos, B'.pos]
    refine congrArg _ (N29_1.tipLog_congr (A _ h8).1 ?_).symm
    exact congrArg (insert 0) (image_congr fun t ht => (A t (le_trans ht h8)).2.2)

/-- **Rays with the same past have the same changes in the gap.** -/
theorem ray_times (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (N' : Nic u p d l h') (hb : beforeGap u p l h = beforeGap u p l h')
    (hi : i + 1 ≤ (marks u p l h).length)
    (hA : Agr (run (cut u (before u p l h + (i + 1))) p h).e (run (cut u (before u p l h + (i + 1))) p h').e q)
    (hσ : chT u p h (before u p l h + i) < q) :
    i + 1 ≤ (marks u p l h').length ∧ (∀ j ≤ i, chT u p h' (before u p l h + j) = chT u p h (before u p l h + j)) ∧
      Agr (run u p h).e (run u p h').e (chT u p h (before u p l h + i)) := by
  obtain ⟨S, S', C⟩ := crs_of hv N.full.1.hb N.full.2
  obtain ⟨S₁, S₁', C'⟩ := crs_of hv N'.full.1.hb N'.full.2
  obtain ⟨-, hn, -⟩ := entry_same N.full.1 N'.full.1 C C' hb
  set n := before u p l h with hnd
  obtain ⟨m1, m2, m3⟩ := mark_at hu N.full.1 C hi
  have sr := (stg (p := p) (h := h) u hu).sorted
  have sr' := (stg (p := p) (h := h') u hu).sorted
  have g0 : ∀ {g : PlaneField}, (∀ n, (run (cut u n) p g).e ∈ Good) → ∀ k, (run (cut (cut u (n + (i + 1))) k) p g).e ∈ Good := fun hg k => by
    rw [cut_cut]; exact hg _
  have hst : (run (cut u (n + (i + 1))) p h).stages = (run (cut u (n + (i + 1))) p h').stages := by
    have h1 := pre_det _ (cut_valid hu (n + (i + 1))) (g0 N.good) (g0 N'.good) q (fun t ht => hA.past ht) q le_rfl
    have e1 := stages_cut (p := p) (h := h) u hu (n + (i + 1))
    have h2 : (run (cut u (n + (i + 1))) p h).stages.filter (fun x => decide (x.2 ≤ q)) = (run (cut u (n + (i + 1))) p h).stages := by
      refine List.filter_eq_self.2 fun x hx => decide_eq_true (le_trans ?_ hσ.le)
      rw [e1] at hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take] at hk
      rw [List.getElem_take, chT_eq m1]
      rcases (show k ≤ n + i by omega).lt_or_eq with h3 | rfl
      · exact (List.pairwise_iff_getElem.1 sr k (n + i) _ m1 h3).le
      · exact le_rfl
    rw [h2] at h1
    have hl : (run (cut u (n + (i + 1))) p h).stages.length = n + (i + 1) := by rw [e1, List.length_take]; omega
    have hl' : (run (cut u (n + (i + 1))) p h').stages.length ≤ n + (i + 1) :=
      (stg (p := p) (h := h') _ (cut_valid hu _)).len.trans (by unfold cut; rw [List.length_take]; omega)
    have h4 : (run (cut u (n + (i + 1))) p h').stages.filter (fun x => decide (x.2 ≤ q)) = (run (cut u (n + (i + 1))) p h').stages :=
      List.filter_sublist.eq_of_length_le (by rw [← h1, hl]; exact hl')
    rw [h4] at h1; exact h1
  rw [stages_cut u hu, stages_cut u hu] at hst
  have hget : ∀ j ≤ i, (run u p h').stages[n + j]? = (run u p h).stages[n + j]? := fun j hj => by
    have := congrArg (fun L => L[n + j]?) hst
    simp only [List.getElem?_take, show n + j < n + (i + 1) by omega, ite_true] at this
    exact this.symm
  have hT : ∀ j ≤ i, chT u p h' (n + j) = chT u p h (n + j) := fun j hj => by unfold chT; rw [hget j hj]
  have m1' : n + i < (run u p h').stages.length := by
    have := hget i le_rfl
    rw [List.getElem?_eq_getElem m1] at this
    exact (List.getElem?_eq_some_iff.1 this).1
  have aft' : ∀ {g : PlaneField}, (run u p g).stages.Pairwise (fun x y => x.2 < y.2) → ∀ hg : n + i < (run u p g).stages.length,
      ∀ x, (run u p g).stages[n + (i + 1)]? = some x → (chT u p g (n + i)) < x.2 := fun {g} hs hg x hx => by
    obtain ⟨hl, hx'⟩ := List.getElem?_eq_some_iff.1 hx
    rw [chT_eq hg, ← hx']
    exact List.pairwise_iff_getElem.1 hs _ _ hg hl (by omega)
  have A1 := cut_pre (p := p) (h := h) u hu (n + (i + 1)) _ (aft' sr m1)
  have A2 := cut_pre (p := p) (h := h') u hu (n + (i + 1)) _ (aft' sr' m1')
  rw [hT i le_rfl] at A2
  have A := A1.trans ((hA.mono hσ.le).trans A2.symm)
  refine ⟨?_, hT, A⟩
  have h5 := (lt_marks (i := i) hu N.full.1.hb C).1 hi
  refine (lt_marks (i := i) hu N'.full.1.hb C').2 ?_
  rw [hn]
  have hw : wpt u p (n + i) h' = wpt u p (n + i) h := by
    rw [wpt_eq m1', wpt_eq m1, ← chT_eq m1', ← chT_eq m1, hT i le_rfl]
    have := line_agr N.full.1 N'.full.1 A _ ⟨(ck_mem _).1.le, le_rfl⟩
    show pt (lineArc _ (at' _)) = pt (lineArc _ (at' _))
    rw [this]
  exact ⟨m1', by rw [hw]; exact h5.2.1, by rw [hw]; exact h5.2.2⟩

theorem own_same {T : OwnTest} (hT : T.valid) {r : SwitchRecord} {a b : Stage} {t : ℝ≥0} (ha : T r a = t) (h : a.readAt t = b.readAt t) :
    T r b = t := by
  have h1 : T r b ≤ t := (hT.2 r a b t h).1 ha.le
  refine h1.antisymm (not_lt.1 fun h2 => ?_)
  have hn : T r b ≠ ⊤ := h2.ne_top
  set s := (T r b).toNNReal with hs
  have h3 : T r b = s := (ENNReal.coe_toNNReal hn).symm
  have h4 : s < t := by rw [h3] at h2; exact ENNReal.coe_lt_coe.1 h2
  have h5 := (hT.2 r a b s (N40_1Fin.readAt_mono h4.le h)).2 h3.le
  rw [ha] at h5
  exact absurd (ENNReal.coe_le_coe.1 h5) (not_le.2 h4)

theorem gam_img {f f' : ℝ → ℂ} {b : ℝ} (h0 : 0 ≤ S) (hL : ∀ V ∈ Icc (0 : ℝ) b, lineArc f' V = lineArc f V) :
    Gam l f '' Icc S b = Gam l f' '' Icc S b := (N42_4Fin.gam_eq (l := l) h0 hL).image_eq

theorem eqs_own (u : StrictPlan) (p : Seed) (l : Lens) (h h' : PlaneField) (T : ℕ → OwnTest) : Eqs (own u p l h T 0) (own u p l h' T 0) := by
  have e : ∀ h, own u p l h T 0 = SwitchState.start p.q (gapHeights p.q) 0 (l.field p 0 h) := fun h => rfl
  rw [e, e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Two strands from equal states with the same points. -/
theorem cut_twin {k θ : ℝ} {c c' : SwitchState} (E : Eqs c c') (s1 : N42_4Fin.Sound k c θ) (s2 : N42_4Fin.Sound k c' θ) (r1 : c.runs k θ)
    (r2 : c'.runs k θ) {t t' : ℝ≥0} (t0 : 0 < t) (tl : (t : ℝ≥0∞) < (c.strand k θ).life) (t0' : 0 < t') (tl' : (t' : ℝ≥0∞) < (c'.strand k θ).life)
    (i3 : c.past.trace ∪ pnt k c θ '' Iic t = c'.past.trace ∪ pnt k c' θ '' Iic t') :
    t = t' ∧ (c.strand k θ).readAt t = (c'.strand k θ).readAt t := by
  have g := (s1.2 r1).ok.reg
  have g' := (s2.2 r2).ok.reg
  rw [← E.turn] at g'
  have E' : Eqs c' c := ⟨E.chart.symm, E.w.symm, E.past.symm, E.last.symm, E.record.symm⟩
  have h3 := subset_antisymm (pts_sub E s1.1 g g' t0 tl.le tl'.le i3.le) (pts_sub E' s2.1 g' g t0' tl'.le tl.le i3.ge)
  have k1 : InjOn (c.strand k θ).η (Icc 0 t) := g.inj.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans tl.le
  have k2 : InjOn (c'.strand k θ).η (Icc 0 t') := g'.inj.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans tl'.le
  have h4 := ends_same g.cont.continuousOn g'.cont.continuousOn k1 k2 h3 (g.gen.1.1.trans g'.gen.1.1.symm)
  exact read_same g g' t0 t0' tl tl' h3 h4

/-- One more piece of the own state, for two fields with the same ray up to the change. -/
theorem det_step (hu : u.valid) (hT : ∀ n, (T n).valid) (hv : l.valid) (G : Gd u p d l T h) (G' : Gd u p d l T h')
    (hb : beforeGap u p l h = beforeGap u p l h') {j : ℕ} (A : Arv u p l T (j + 1) h) (A' : Arv u p l T j h') (H' : Held u p l h' T j)
    (hm : j < (marks u p l h').length) (hc : chT u p h' (before u p l h + j) = chT u p h (before u p l h + j))
    (hA : Agr (run u p h).e (run u p h').e (chT u p h (before u p l h + j))) (E : Eqs (own u p l h T j) (own u p l h' T j)) :
    Arv u p l T (j + 1) h' ∧ Eqs (own u p l h T (j + 1)) (own u p l h' T (j + 1)) := by
  obtain ⟨S, S', C⟩ := crs_of hv G.nic.full.1.hb G.nic.full.2
  obtain ⟨S₁, S₁', C'⟩ := crs_of hv G'.nic.full.1.hb G'.nic.full.2
  obtain ⟨hS, hn, -⟩ := entry_same G.nic.full.1 G'.nic.full.1 C C' hb
  subst hS
  have hj1 : j < (marks u p l h).length := A.le
  obtain ⟨t, ht⟩ := gap_ex hu hv G.nic G.fair hj1 (A.rc j (Nat.le_succ j)) (A.hd j (Nat.lt_succ_self j))
  obtain ⟨t', ht'⟩ := gap_ex hu hv G'.nic G'.fair hm (A'.rc j le_rfl) H'
  obtain ⟨i1, s1, r1⟩ := stp_img hu hv G.nic G.fair C hj1 (A.rc j (Nat.le_succ j)) (A.hd j (Nat.lt_succ_self j)) ht
  obtain ⟨i2, s2, r2⟩ := stp_img hu hv G'.nic G'.fair C' hm (A'.rc j le_rfl) H' ht'
  have him : Gam l (line u p h).pos '' Icc S₁ (at' (chT u p h (before u p l h + j))) =
      Gam l (line u p h').pos '' Icc S₁ (at' (chT u p h' (before u p l h' + j))) := by
    rw [hn, hc]
    have hln := line_agr G.nic.full.1 G'.nic.full.1 hA
    exact gam_img C.hS.1 hln
  have i3 := i1.trans (him.trans i2.symm)
  rw [hn] at s2 r2
  have tl' := ht'.2.1
  unfold nxt at tl'
  rw [hn] at tl' i3
  obtain ⟨h5, h6⟩ := cut_twin E s1 s2 r1 r2 ht.1 ht.2.1 ht'.1 tl' i3
  have v1 := stp_val hu hv G.nic G.fair A ht
  have v2 : T j (own u p l h' T j).record (nxt u p l h' T j) = t := by
    refine own_same (hT j) (a := nxt u p l h T j) (by rw [← E.record]; exact v1) ?_
    unfold nxt; rw [hn]; exact h6
  have hR := (gap_step hu hv G'.nic G'.fair A'.le (A'.rc j le_rfl) H' (fun _ => ⟨t, h5 ▸ ht', v2⟩)
    fun h => absurd hm (by omega)).1 hm
  have A2 : Arv u p l T (j + 1) h' := by
    refine ⟨hm, fun r hr => ?_, fun r hr => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hr) with h1 | rfl
      · exact A'.rc r (Nat.lt_succ_iff.1 h1)
      · exact hR
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | rfl
      · exact A'.hd r h1
      · exact H'
  refine ⟨A2, ?_⟩
  have e1 : own u p l h T (j + 1) = (own u p l h T j).step p.q (ins u T (before u p l h) j) := N42_4Fin.sta_succ _ _ _ _
  have e2 : own u p l h' T (j + 1) = (own u p l h' T j).step p.q (ins u T (before u p l h) j) := by
    rw [← hn]; exact N42_4Fin.sta_succ _ _ _ _
  have d1 := ((A.rc (j + 1) le_rfl).resolve_left (Nat.succ_ne_zero j)).1
  have d2 := (hR.resolve_left (Nat.succ_ne_zero j)).1
  have p1 := rch_img hu hv G.nic.full.1 C hj1 (A.rc (j + 1) le_rfl)
  have p2 := rch_img hu hv G'.nic.full.1 C' hm hR
  have p3 := p1.trans (him.trans p2.symm)
  rw [e1, e2] at p3 ⊢
  rw [e1] at d1
  rw [e2] at d2
  have w1 : cta p.q (own u p l h T j) (ins u T (before u p l h) j) = t := v1
  have w2 : cta p.q (own u p l h' T j) (ins u T (before u p l h) j) = t := by
    have := v2; unfold nxt at this; rw [hn] at this; exact this
  exact (step_det (i := ins u T (before u p l h) j) E s1 s2 d1 d2 (by rw [w1]; exact ENNReal.coe_pos.2 ht.1) (by rw [w2]; exact ENNReal.coe_pos.2 ht.1) p3).2.2

/-- **The own states from the ray.** -/
theorem det_ray (hu : u.valid) (hT : ∀ n, (T n).valid) (hv : l.valid) (G : Gd u p d l T h) (G' : Gd u p d l T h')
    (hb : beforeGap u p l h = beforeGap u p l h') (hQ : ∀ j < i, Arv u p l T j h' → Held u p l h' T j) (A : Arv u p l T i h)
    (hA : Agr (run (cut u (before u p l h + i)) p h).e (run (cut u (before u p l h + i)) p h').e q)
    (hσ : ∀ j < i, chT u p h (before u p l h + j) < q) :
    Arv u p l T i h' ∧ Eqs (own u p l h T i) (own u p l h' T i) := by
  rcases i with _ | i
  · exact ⟨arv_zero, eqs_own u p l h h' T⟩
  obtain ⟨m1, m2, m3⟩ := ray_times hu hv G.nic G'.nic hb A.le hA (hσ i (Nat.lt_succ_self i))
  have sr := (stg (p := p) (h := h) u hu).sorted
  obtain ⟨S, S', C⟩ := crs_of hv G.nic.full.1.hb G.nic.full.2
  have hm := (mark_at hu G.nic.full.1 C (j := i) A.le).1
  have key : ∀ j ≤ i + 1, Arv u p l T j h' ∧ Eqs (own u p l h T j) (own u p l h' T j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨arv_zero, eqs_own u p l h h' T⟩
    | succ j ih =>
      intro hj
      obtain ⟨A', E⟩ := ih (by omega)
      refine det_step hu hT hv G G' hb (A.mono hj) A' (hQ j (by omega) A') (by omega) (m2 j (by omega)) (m3.mono ?_) E
      rw [chT_eq (by omega), chT_eq hm]
      rcases (show j ≤ i by omega).lt_or_eq with h1 | rfl
      · exact (List.pairwise_iff_getElem.1 sr _ _ (by omega) hm (by omega)).le
      · exact le_rfl
  exact key _ le_rfl

/-- **The times of the changes from the own past.** -/
theorem rec_times (hu : u.valid) (hv : l.valid) (N : Nic u p d l h) (N' : Nic u p d l h') (hb : beforeGap u p l h = beforeGap u p l h')
    (h1 : i < (marks u p l h).length) (h1' : i < (marks u p l h').length) (h2 : Reached u p l h T (i + 1)) (h2' : Reached u p l h' T (i + 1))
    (he : (own u p l h T (i + 1)).past = (own u p l h' T (i + 1)).past) :
    chT u p h (before u p l h + i) = chT u p h' (before u p l h + i) ∧
      EqOn (run u p h).e.η (run u p h').e.η (Iic (chT u p h (before u p l h + i))) := by
  have B := N.full.1
  have B' := N'.full.1
  obtain ⟨S, S', C⟩ := crs_of hv B.hb N.full.2
  obtain ⟨S₁, S₁', C'⟩ := crs_of hv B'.hb N'.full.2
  obtain ⟨hS, hn, hL⟩ := entry_same B B' C C' hb
  subst hS
  have e1 := rch_img hu hv B C h1 h2
  have e2 := rch_img hu hv B' C' h1' h2'
  rw [he, e2, hn] at e1
  have a1 := (mark_at hu B C h1).2.1
  have a2 := (mark_at hu B' C' h1').2.1
  rw [hn] at a2
  have h3 := Crs.lift hv C C' (Ioo_subset_Icc_self a1) (Ioo_subset_Icc_self a2) hL e1.symm
  obtain ⟨c1, c2⟩ := arc_det B.hb B'.hb B.ex B'.ex B.gen B'.gen (ck_mem _) (ck_mem _) h3
  refine ⟨?_, by rwa [show N29_5Fin.lt (at' (chT u p h (before u p l h + i))) = _ from lt_ck _] at c2⟩
  have := congrArg N29_5Fin.lt c1
  rwa [lt_ck, lt_ck] at this

end IGBlueprint.Lib.N40_4Fin
