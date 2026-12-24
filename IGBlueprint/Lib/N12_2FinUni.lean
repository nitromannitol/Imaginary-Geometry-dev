import IGBlueprint.Lib.N12_2FinSet

/-!
# Node 12.2: a simple end is uninterrupted

`uni`: a side run with a simple end satisfies the conditions of `Walks.uninterrupted` at this end.
The case of a positive wall value: `pos_bottom` and `pos_top` give the common initial part of both outward paths.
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
open IGBlueprint.Lib.N10_9Fin (Sgl sgl_of)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {r : SideRun} {e : End} {h : HField} {d : ℝ}

/-- The order of the points of a simple curve and two initial parts. -/
theorem ord_gen {a : Curve} (ha : a.Simple) {Q W : Set Sph} (hQ : IsClosed Q) (hc : IsPreconnected Q) (hs : Q ⊆ a.trace)
    (h0 : a.start ∈ Q) (hW : IsClosed W) (hcW : IsPreconnected W) (hsW : W ⊆ a.trace) (h0W : a.start ∈ W) {w : Sph} (hw : w ∈ W)
    (hw' : w ∉ Q) : Q ⊆ W := by
  obtain ⟨t, ht, e1⟩ := initial ha hQ hc hs h0
  obtain ⟨s, hs1, e2⟩ := initial ha hW hcW hsW h0W
  obtain ⟨u, hu, rfl⟩ := hsW hw
  have h1 : t < u := not_le.1 fun h => hw' ((e1 u hu).2 h)
  have h2 := (e2 u hu).1 hw
  intro z hz
  obtain ⟨v, hv, rfl⟩ := hs hz
  exact (e2 v hv).2 (((e1 v hv).1 hz).trans (h1.le.trans h2))

theorem safe_run (H : RunOK r e h) (hM : Middle r.M) : halfChord (r.all h).1 ∧ halfChord (shield (r.all h)) ∧
    (r.all h).1.Simple ∧ (shield (r.all h)).Simple := by
  have g : ∀ b, (psg r h b).good := fun b => by
    obtain ⟨m, m0, m1⟩ := exists_end (H.ord b) (H.val b) (H.reg b)
    exact (end_at (H.ord b) (H.val b) (H.reg b) m0 m1).1
  have := safe_of_good hM (s := r.s) (p := r.up h) rfl (g false) (g true)
  exact ⟨this.1, this.2.1, this.2.2.1, N14_1.simple_rev this.2.2.2.1⟩

/-- The data of the common initial part. -/
structure Cmn (r : SideRun) (e : End) (h : HField) (d : ℝ) (W : Set Sph) : Prop where
  cl : IsClosed W
  con : IsPreconnected W
  sub : W ⊆ (r.all h).1.trace
  sub' : W ⊆ (r.all h).2.trace
  tp : tip e ∈ W
  ne : ∃ w ∈ W, w ≠ tip e
  nr : (r.all h).2.trace ∩ e.near d ⊆ W

/-- What is used of the single piece in the first pass. -/
structure Fst (r : SideRun) (e : End) (h : HField) (d : ℝ) (Q : Set Sph) : Prop where
  ok : RunOK r e h
  mid : Middle r.M
  st : ∀ n, r.stochastic h (true, n) → Disjoint (r.piece h (true, n)).trace (e.near d)
  cl : IsClosed Q
  con : IsPreconnected Q
  sub : Q ⊆ (r.all h).1.trace
  tp : tip e ∈ Q
  thin : Thn Q
  nr : (r.all h).1.trace ∩ e.near d ⊆ Q

theorem pole_ne : pole ≠ pt 0 := OnePoint.infty_ne_coe 0

theorem pt_of (H : RunOK r e h) {m : ℕ} (m0 : ((psg r h true).cursor m).done = false) (m1 : ((psg r h true).cursor (m + 1)).done = true)
    {n : ℕ} (hn : n ≤ m) {y : ℝ} (hy : bp r.s.opp y ∈ ((psg r h true).cursor n).chart '' (pieceOf (psg r h true).k (psg r h true).side
      ((psg r h true).cursor n)).trace) : sh r h y ∈ (r.all h).2.trace :=
  (pth_pieces H true m0 m1).2 ⟨n, hn, by rw [H.piece_trace (nd_le m0 hn)]; exact ⟨_, hy, rfl⟩⟩

/-- The last run of connectors. -/
theorem cover (H : RunOK r e h) {m : ℕ} (m0 : ((psg r h true).cursor m).done = false) (m1 : ((psg r h true).cursor (m + 1)).done = true)
    {τ : ℕ → ℝ} (t1 : ∀ n ≤ m, Pos (psg r h true) n (τ n)) {j : ℕ} (hjm : j ≤ m)
    (hj1 : ∀ n, j ≤ n → n ≤ m → ¬ ((psg r h true).cursor n).w.ready) :
    insert (pt 0) (sh r h '' Ici (τ j)) ⊆ (r.all h).2.trace := by
  have hend := conn_end (H.ord true) (H.val true) (H.reg true) m0 m1 (hj1 m hjm le_rfl) (t1 m le_rfl)
  refine insert_subset ?_ ?_
  · refine (pth_pieces H true m0 m1).2 ⟨m, le_rfl, ?_⟩
    rw [H.piece_trace m0, hend]
    exact ⟨pole, Or.inl rfl, frame_pole H⟩
  · rintro _ ⟨y, hy, rfl⟩
    by_contra hno
    have key : ∀ n, j ≤ n → n ≤ m → τ n ≤ y := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => hy
      | succ n hn ih =>
        intro hnm
        by_contra h4
        refine hno (pt_of H m0 m1 (by omega : n ≤ m) ?_)
        rw [conn_mid (H.ord true) (H.val true) (H.reg true) (nd_le m0 hnm) (hj1 n hn (by omega)) (t1 n (by omega)) (t1 _ hnm)]
        exact ⟨y, ⟨ih (by omega), (not_le.1 h4).le⟩, rfl⟩
    refine hno (pt_of H m0 m1 le_rfl ?_)
    rw [hend]
    exact Or.inr ⟨y, key m hjm le_rfl, rfl⟩

/-- The common initial part at the bottom. -/
theorem pos_bottom {Q : Set Sph} (F : Fst r .bottom h d Q) (hd : 0 < End.bottom.displacement r.u) : ∃ W, Cmn r .bottom h d W := by
  have H := F.ok
  obtain ⟨m, m0, m1⟩ := exists_end (H.ord true) (H.val true) (H.reg true)
  obtain ⟨τ, t1, t2, t3, t4⟩ := times (H.ord true) (H.val true) (H.reg true) m0
  have hrm : ¬ ((psg r h true).cursor m).w.ready := fun hr => by
    refine H.nc true (not_lt.1 fun ht => ?_) m ⟨m0, hr⟩ ?_
    · have h2 : 0 < (psg r h (!aw End.bottom)).data.top := ht
      exact absurd (H.lst.1 h2) hd.le.not_gt
    · have hl := last_of_done (H.ord true) (H.val true) (H.reg true) m0 m1
      unfold isLast at hl
      rwa [ite_eq_left hr] at hl
  -- the last run of connectors
  have hex : ∃ j, ∀ n, j ≤ n → n ≤ m → ¬ ((psg r h true).cursor n).w.ready := ⟨m, fun n h1 h2 => by
    rw [show n = m by omega]; exact hrm⟩
  set j := Nat.find hex with hj
  have hj1 := Nat.find_spec hex
  have hjm : j ≤ m := Nat.find_min' hex fun n h1 h2 => by rw [show n = m by omega]; exact hrm
  have hj2 : 0 < j → ((psg r h true).cursor (j - 1)).w.ready := fun h0 => by
    by_contra hr
    have := Nat.find_min hex (show j - 1 < j by omega)
    refine this fun n h1 h2 => ?_
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]; exact hr
    · exact hj1 n (by omega) h2
  obtain ⟨c1, c2⟩ := tail_set H (τ j)
  refine ⟨insert (pt 0) (sh r h '' Ici (τ j)), c1, c2, ?_, ?_, Or.inl rfl, ⟨sh r h (τ j), Or.inr ⟨_, self_mem_Ici, rfl⟩, sh_ne H _⟩, ?_⟩
  · refine insert_subset ?_ ?_
    · have := (safe_run H F.mid).1.1; rw [← this]; exact start_mem _
    · rintro _ ⟨y, hy, rfl⟩; exact sh_mem H ((t4 j hjm).trans hy)
  · exact cover H m0 m1 t1 hjm hj1
  · rintro z ⟨hz, hz'⟩
    obtain ⟨n, hn, h2⟩ := (pth_pieces H true m0 m1).1 hz
    by_cases hr : ((psg r h true).cursor n).w.ready
    · exact absurd hz' (disjoint_left.1 (F.st n ⟨(used_iff true m0 m1 n).2 hn, hr⟩) h2)
    rw [H.piece_trace (nd_le m0 hn)] at h2
    obtain ⟨q, hq, rfl⟩ := h2
    rcases hn.lt_or_eq with h4 | rfl
    · rw [conn_mid (H.ord true) (H.val true) (H.reg true) (nd_le m0 (show n + 1 ≤ m from h4)) hr (t1 n hn) (t1 (n + 1) h4)] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      by_cases h5 : j ≤ n
      · refine Or.inr ⟨y, ?_, rfl⟩
        rcases h5.eq_or_lt with h6 | h6
        · rw [h6]; exact hy.1
        · exact (t3 _ _ h6 hn).le.trans hy.1
      exfalso
      have hy' : sh r h y ∈ End.bottom.near d := hz'
      have hr1 := hj2 (by omega)
      have h6 : n < j - 1 := lt_of_le_of_ne (by omega) fun h => hr (h ▸ hr1)
      have hyt : y ≤ τ (j - 1) := by
        rcases (show n + 1 ≤ j - 1 from h6).eq_or_lt with h7 | h7
        · rw [← h7]; exact hy.2
        · exact hy.2.trans (t3 _ _ h7 (by omega)).le
      have hy0 : 0 ≤ y := (t4 n hn).trans hy.1
      obtain ⟨x, hx, hxQ⟩ := launch H (nd_le m0 (show j - 1 ≤ m by omega)) hr1 (t1 (j - 1) (by omega)) F.thin one_pos
      have hx0 : 0 ≤ x := (t4 (j - 1) (by omega)).trans hx.1.le
      obtain ⟨b1, b2⟩ := tail_set H x
      have hst : (r.all h).1.start = tip .bottom := (safe_run H F.mid).1.1
      have h7 := ord_gen (safe_run H F.mid).2.2.1 F.cl F.con F.sub (hst ▸ F.tp) b1 b2 (insert_subset (by
        rw [← show (r.all h).1.start = pt 0 from hst]; exact start_mem _) (by
        rintro _ ⟨y, hy, rfl⟩; exact sh_mem H (hx0.trans hy))) (Or.inl hst) (Or.inr ⟨x, self_mem_Ici, rfl⟩) hxQ
        (F.nr ⟨sh_mem H hy0, hy'⟩)
      rcases h7 with h7 | ⟨y', h7, h8⟩
      · exact sh_ne H _ h7
      · rw [sh_inj H h8] at h7
        have : x ≤ y := h7
        linarith [hx.1]
    · rw [conn_end (H.ord true) (H.val true) (H.reg true) m0 m1 hr (t1 n hn)] at hq
      rcases hq with rfl | ⟨y, hy, rfl⟩
      · exact Or.inl (frame_pole H)
      · refine Or.inr ⟨y, ?_, rfl⟩
        rcases hjm.eq_or_lt with h6 | h6
        · rw [h6]; exact hy
        · exact (t3 _ _ h6 hn).le.trans hy

/-- The common initial part at the top. -/
theorem pos_top {Q : Set Sph} (F : Fst r .top h d Q) (hd : End.top.displacement r.u < 0) : ∃ W, Cmn r .top h d W := by
  have H := F.ok
  obtain ⟨m, m0, m1⟩ := exists_end (H.ord true) (H.val true) (H.reg true)
  obtain ⟨τ, t1, t2, t3, t4⟩ := times (H.ord true) (H.val true) (H.reg true) m0
  have hr0 : ¬ ((psg r h true).cursor 0).w.ready := fun hr => by
    have h2 : 0 < (psg r h (aw End.top)).data.bottom := (N8_4Fin.pw_ready (H.ord true) _ (H.val true)).1 hr
    exact absurd (H.fst.1 h2) hd.le.not_gt
  have hS := safe_run H F.mid
  have hpole : sh r h 0 = pole := sh_zero H
  have t0 := t2
  by_cases hall : ∀ n, 0 ≤ n → n ≤ m → ¬ ((psg r h true).cursor n).w.ready
  · obtain ⟨c1, c2⟩ := tail_set H (τ 0)
    have hc := cover H m0 m1 t1 (Nat.zero_le m) hall
    rw [t2] at c1 c2 hc
    refine ⟨_, c1, c2, insert_subset (by have := hS.1.1; rw [← this]; exact start_mem _) ?_, hc, Or.inr ⟨0, self_mem_Ici, hpole⟩,
      ⟨pt 0, Or.inl rfl, pole_ne.symm⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact sh_mem H hy
    · rintro z ⟨hz, -⟩
      obtain ⟨n, hn, h2⟩ := (pth_pieces H true m0 m1).1 hz
      obtain ⟨q, hq, rfl⟩ := piece_conn H (nd_le m0 hn) (hall n (Nat.zero_le _) hn) h2
      rcases rim_cases hq with rfl | ⟨x, hx, rfl⟩
      · exact Or.inl (frame_pole H)
      · have hx : 0 ≤ r.s.opp.sign * x := hx
        refine Or.inr ⟨r.s.opp.sign * x, hx, ?_⟩
        show r.frame h (true, 0) (realPt (r.s.opp.sign * (r.s.opp.sign * x))) = _
        rw [sgn]
  push Not at hall
  have hex : ∃ n, n ≤ m ∧ ((psg r h true).cursor n).w.ready := let ⟨n, _, h1, h2⟩ := hall; ⟨n, h1, h2⟩
  set j := Nat.find hex with hj
  obtain ⟨hjm, hjr⟩ := Nat.find_spec hex
  have hj1 : ∀ n < j, ¬ ((psg r h true).cursor n).w.ready := fun n hn hr => Nat.find_min hex hn ⟨by omega, hr⟩
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => hr0 (by have := hjr; rwa [← hj, h0] at this)
  have hτ : 0 < τ j := by rw [← t2]; exact t3 0 j hj0 hjm
  obtain ⟨c1, c2⟩ := head_set H (τ j)
  refine ⟨sh r h '' Icc 0 (τ j), c1, c2, ?_, ?_, ⟨0, ⟨le_rfl, hτ.le⟩, hpole⟩, ⟨sh r h (τ j), ⟨_, ⟨hτ.le, le_rfl⟩, rfl⟩, fun h1 => ?_⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact sh_mem H hy.1
  · rintro _ ⟨y, hy, rfl⟩
    by_contra hno
    have key : ∀ n, n < j → τ n ≤ y := by
      intro n
      induction n with
      | zero => exact fun _ => t2.le.trans hy.1
      | succ n ih =>
        intro hn
        by_contra h4
        refine hno (pt_of H m0 m1 (by omega : n ≤ m) ?_)
        rw [conn_mid (H.ord true) (H.val true) (H.reg true) (nd_le m0 (show n + 1 ≤ m by omega)) (hj1 n (by omega)) (t1 n (by omega))
          (t1 _ (by omega))]
        exact ⟨y, ⟨ih (by omega), (not_le.1 h4).le⟩, rfl⟩
    refine hno (pt_of H m0 m1 (by omega : j - 1 ≤ m) ?_)
    have e : j - 1 + 1 = j := by omega
    rw [conn_mid (H.ord true) (H.val true) (H.reg true) (nd_le m0 (show j - 1 + 1 ≤ m by omega)) (hj1 _ (by omega)) (t1 _ (by omega))
      (t1 _ (by omega)), e]
    exact ⟨y, ⟨key _ (by omega), hy.2⟩, rfl⟩
  · have h2 : sh r h (τ j) = sh r h 0 := h1.trans hpole.symm
    exact hτ.ne' (sh_inj H h2)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨n, hn, h2⟩ := (pth_pieces H true m0 m1).1 hz
    by_cases hr : ((psg r h true).cursor n).w.ready
    · exact absurd hz' (disjoint_left.1 (F.st n ⟨(used_iff true m0 m1 n).2 hn, hr⟩) h2)
    have hnj : n ≠ j := fun h => hr (h ▸ hjr)
    obtain ⟨hB, hB'⟩ : (∀ y, bp r.s.opp y ∈ ((psg r h true).cursor n).chart '' (pieceOf (psg r h true).k (psg r h true).side
        ((psg r h true).cursor n)).trace → τ n ≤ y ∧ (n < m → y ≤ τ (n + 1))) ∧ ((psg r h true).cursor n).chart ''
        (pieceOf (psg r h true).k (psg r h true).side ((psg r h true).cursor n)).trace ⊆ insert pole (range (bp r.s.opp)) := by
      rcases hn.lt_or_eq with h4 | rfl
      · rw [conn_mid (H.ord true) (H.val true) (H.reg true) (nd_le m0 (show n + 1 ≤ m from h4)) hr (t1 n hn) (t1 (n + 1) h4)]
        refine ⟨?_, ?_⟩
        · rintro y ⟨y', hy', e⟩
          obtain rfl := bp_inj _ e
          exact ⟨hy'.1, fun _ => hy'.2⟩
        · rintro _ ⟨y, -, rfl⟩; exact Or.inr ⟨y, rfl⟩
      · rw [conn_end (H.ord true) (H.val true) (H.reg true) m0 m1 hr (t1 n hn)]
        refine ⟨?_, ?_⟩
        · rintro y (e | ⟨y', hy', e⟩)
          · exact absurd e (OnePoint.coe_ne_infty _)
          · obtain rfl := bp_inj _ e
            exact ⟨hy', fun h => absurd h (lt_irrefl _)⟩
        · rintro _ (rfl | ⟨y, -, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨y, rfl⟩
    rw [H.piece_trace (nd_le m0 hn)] at h2
    obtain ⟨q, hq, rfl⟩ := h2
    rcases hB' hq with rfl | ⟨y, rfl⟩
    · have h5 : r.frame h (true, 0) pole ∈ End.top.near d := hz'
      rw [frame_pole H] at h5
      rcases near_iff.1 h5 with h6 | h6
      · exact absurd h6.symm pole_ne
      · exact absurd rfl h6.1
    obtain ⟨hy1, hy2⟩ := hB y hq
    have hy0 : 0 ≤ y := (t4 n hn).trans hy1
    refine ⟨y, ⟨hy0, ?_⟩, rfl⟩
    rcases lt_or_gt_of_ne hnj with h5 | h5
    · have h6 := hy2 (by omega)
      rcases (show n + 1 ≤ j from h5).eq_or_lt with h7 | h7
      · rw [← h7]; exact h6
      · exact h6.trans (t3 _ _ h7 hjm).le
    -- a point behind a launch
    by_contra h6
    have h6 := not_le.1 h6
    obtain ⟨x, hx, hxQ⟩ := launch H (nd_le m0 hjm) hjr (t1 j hjm) F.thin (sub_pos.2 h6)
    obtain ⟨b1, b2⟩ := head_set H x
    have hst : (e : Curve) → e = (r.all h).1.rev → e.start = pole := fun e he => by rw [he, N31_6.start_rev]; exact hS.1.2.1
    have htr : (r.all h).1.rev.trace = (r.all h).1.trace := N14_1.trace_rev_eq _
    have h7 := ord_gen (N14_1.simple_rev hS.2.2.1) F.cl F.con (htr ▸ F.sub) (hst _ rfl ▸ F.tp) b1 b2 (by
      rw [htr]; rintro _ ⟨y, hy, rfl⟩; exact sh_mem H hy.1) ⟨0, ⟨le_rfl, hτ.le.trans hx.1.le⟩, hpole.trans (hst _ rfl).symm⟩
      ⟨x, ⟨hτ.le.trans hx.1.le, le_rfl⟩, rfl⟩ hxQ (F.nr ⟨sh_mem H hy0, hz'⟩)
    obtain ⟨y', h8, h9⟩ := h7
    rw [sh_inj H h9] at h8
    linarith [h8.2, hx.2]

/-- **A simple end is uninterrupted.** -/
theorem uni (H : RunOK r e h) (hM : Middle r.M) (hs : r.simpleEnd e d h) :
    Clauses (e.near d) r.s (e.wallValue r.u) (e.outward (r.all h).1) (e.outward (shield (r.all h))) := by
  obtain ⟨g1, g2, g3, g4⟩ := safe_run H hM
  obtain ⟨hN, hs⟩ := hs
  have tr1 := out_trace e (r.all h).1
  have tr2 : (e.outward (shield (r.all h))).trace = (r.all h).2.trace := (out_trace e _).trans (rev_trace _)
  have fin : ∀ {c : Curve}, halfChord c → (e.outward c).finish ∉ e.near d := fun hc h1 => by
    rw [out_finish hc] at h1
    rcases near_iff.1 h1 with h2 | ⟨h2, h3, -⟩
    · cases e
      · exact pole_ne h2
      · exact pole_ne h2.symm
    · cases e
      · exact h3 rfl
      · exact h2 rfl
  have hdw : e.displacement r.u = if e = .bottom then e.wallValue r.u else -e.wallValue r.u := by cases e <;> rfl
  split_ifs at hs with h0
  · obtain ⟨-, h1, h2⟩ := hs
    have h3 : e.wallValue r.u = 0 := by rw [h0] at hdw; cases e <;> simpa using hdw.symm
    rw [h3]
    exact cl_zero (out_simple g3) (out_simple g4) (out_start g1) (out_start g2) (fin g1) (fin g2) (tr1 ▸ h1) (tr2 ▸ h2)
  obtain ⟨i, hi⟩ := hs
  have hg := sgl_of H hi h0
  obtain ⟨q1, q2, q3, q4, q5⟩ := piece_set H hg
  have hc4 : (r.all h).2.trace ∩ e.near d = (r.piece h i).trace ∩ e.near d := by rw [← hi.2.2.2.1]; congr 1; exact (rev_trace _).symm
  have haw := hi.2.1
  have hne : e.wallValue r.u ≠ 0 := fun h3 => h0 (by rw [hdw, h3]; simp)
  obtain ⟨b, n⟩ := i
  cases b
  · -- the first pass
    have hpos : 0 < e.wallValue r.u := by
      cases e
      · exact haw.1 rfl
      · by_contra h3
        have h4 : 0 < End.top.displacement r.u := by
          rw [hdw]; simpa using lt_of_le_of_ne (not_lt.1 h3) hne
        have h5 := haw.2 h4
        simp [Leg.away] at h5
    have h5 := first_piece H hM hN hi hg
    have F : Fst r e h d (r.piece h (false, n)).trace :=
      ⟨H, hM, fun n' hn' => hi.2.2.1 _ hn' (by simp), q1, q2, q5, q3, q4, h5⟩
    obtain ⟨W, C⟩ : ∃ W, Cmn r e h d W := by
      cases e
      · exact pos_bottom F (haw.1 rfl)
      · refine pos_top F ?_
        rw [hdw]; simpa using hpos
    refine cl_pos (out_simple g3) (out_simple g4) (out_start g1) (out_start g2) (fin g1) (fin g2) hpos q1 q2 (tr1.symm ▸ q5) q3 q4
      C.cl C.con (tr1.symm ▸ C.sub) (tr2.symm ▸ C.sub') C.tp C.ne ?_ (tr2.symm ▸ C.nr)
    rw [tr1]
    exact fun z hz => ⟨C.nr ⟨(hc4.symm.subset ⟨h5 hz, hz.2⟩).1, hz.2⟩, h5 hz⟩
  · have hneg : e.wallValue r.u < 0 := by
      cases e
      · by_contra h3
        have h5 := haw.2 (lt_of_le_of_ne (not_lt.1 h3) hne.symm)
        simp [Leg.away] at h5
      · have h4 := haw.1 rfl
        rw [hdw] at h4; simpa using h4
    exact cl_neg (out_simple g3) (out_simple g4) (out_start g1) (out_start g2) (fin g1) (fin g2) hneg
      (tr1.symm ▸ first_wall H fun n' hn' => hi.2.2.1 _ hn' (by simp)) q1 q2 (tr2.symm ▸ q5) q3 q4 (tr2.symm ▸ hc4.subset.trans inter_subset_left)

end IGBlueprint.Lib.N12_2Fin
