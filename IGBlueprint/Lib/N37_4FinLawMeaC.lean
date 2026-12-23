import IGBlueprint.Lib.N37_4FinVst

/-!
# Node 37.4, bank heights: a time at which the two banks of a face are open

`Ln.turn_mid`: if a line meets a translate by at least two turns, then it meets there also the translates in between. `Stg`: a fresh rational
time at which the face is in the exterior and its opening is the last contact. `Rays.stage`: such times exist after any two times on
the two banks of a face.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {U : Window} {a : Ray}

theorem Mate.low (m : Mate U a T e) {q : ℝ} (hq : q ≤ T) : Mate U a q e :=
  ⟨m.ln, N28_2Fin.low_alive m.live hq, fun t ht => m.pos t (ht.trans hq), fun j s t h1 h2 => m.arg j s t h1 (h2.trans hq)⟩

theorem deck_cancel {n : ℤ} {z w : ℂ} (h : deck n z = deck n w) : z = w := by unfold deck at h; exact add_right_cancel h

/-- A common point of a line and a higher line is also on each line between them. -/
theorem mem_mid {f g k : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hk : ProperLine k) (h1 : Below f g) (h2 : Below g k) {z : ℂ}
    (hzf : z ∈ range f) (hzk : z ∈ range k) : z ∈ range g := by
  obtain ⟨t, rfl⟩ := hzf
  obtain ⟨u, hu⟩ := hzk
  exact mem_range_of_notMem hg (fun h => (range_notMem_sides hf t).1 (h1.2 h)) fun h => (range_notMem_sides hk u).2 (hu ▸ h2.1 h)

theorem Ln.lineN (h : Ln e) (n : ℤ) : ProperLine (deck n ∘ e.tipLog) := by
  have := (h.fine.addIndex n).line
  rwa [show (e.addIndex n).tipLog = deck n ∘ e.tipLog from funext (N29_1.tipLog_addIndex n)] at this

theorem Ln.mid (h : Ln e) {n : ℕ} {i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ n) {u q : ℝ} (hu : e.tipLog u = deck n (e.tipLog q)) :
    ∃ w, e.tipLog u = deck i (e.tipLog w) := by
  have h1 := below_deck h.fine.line h.below h0
  rw [deck_zero_comp] at h1
  obtain ⟨w, hw⟩ := mem_mid h.fine.line (h.lineN i) (h.lineN n) h1 (below_deck h.fine.line h.below hi) ⟨u, rfl⟩ ⟨q, hu.symm⟩
  exact ⟨w, hw.symm⟩

/-- The order of the contacts, in terms of times. -/
theorem Ln.order (h : Ln e) {u w u' w' : ℝ} (h1 : e.tipLog u = deck 1 (e.tipLog w)) (h2 : e.tipLog u' = deck 1 (e.tipLog w')) :
    u < u' ↔ w < w' := by
  obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
  obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt w
  obtain ⟨s', hs', rfl⟩ := N29_5Fin.exists_lt u'
  obtain ⟨t', ht', rfl⟩ := N29_5Fin.exists_lt w'
  have k : ∀ {s t : ℝ}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → e.tipLog (lt s) = deck 1 (e.tipLog (lt t)) →
      lineArc e.tipLog s = lineArc (deck 1 ∘ e.tipLog) t := fun hs ht h => by
    rw [lineArc_mid hs, lineArc_mid ht, h]; rfl
  have h3 := contact_le_iff h.fine.line h.line' h.below (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self hs)
    (Ioo_subset_Icc_self ht) (k hs' ht' h2) (k hs ht h1)
  rw [lt_lt_iff hs hs', lt_lt_iff ht ht', ← not_le, h3, not_le]

/-- **A time after the first closing contact and before the second one is fresh**, if there is no contact on the open bank. -/
theorem fresh_mid (h : Ln e) {S₁ T₁ q : ℝ} (hc : e.tipLog S₁ = deck 1 (e.tipLog T₁))
    (hq : (T₁ < q ∧ q < S₁ ∧ ∀ w, e.tipLog q ≠ deck 1 (e.tipLog w)) ∨ (S₁ < q ∧ q < T₁ ∧ ∀ w, e.tipLog w ≠ deck 1 (e.tipLog q))) :
    ∀ u < q, e.η u ≠ e.η q := by
  intro u hu he
  rw [← h.fine.exp, ← h.fine.exp] at he
  obtain ⟨n, hn⟩ := exp_eq_deck he
  have hinj := h.fine.line.inj
  have add : ∀ (i j : ℤ) (z : ℂ), deck i (deck j z) = deck (i + j) z := deck_add
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · -- the later point is above
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by push_cast; omega⟩
    have hn' : e.tipLog q = deck ((k + 1 : ℕ) : ℤ) (e.tipLog u) := by
      rw [hn, add]; simp [deck]
    rcases hq with ⟨-, -, hno⟩ | ⟨h1, h2, -⟩
    · obtain ⟨w, hw⟩ := h.mid (i := 1) zero_le_one (by push_cast; omega) hn'
      exact hno w hw
    · clear hn he
      have key : ∀ k : ℕ, ∀ u < T₁, e.tipLog q ≠ deck ((k + 1 : ℕ) : ℤ) (e.tipLog u) := by
        intro k
        induction k with
        | zero => intro u hu hc'
                  exact absurd ((h.order hc (by simpa using hc')).1 h1) (not_lt.2 hu.le)
        | succ k ih =>
          intro u hu hc'
          obtain ⟨w, hw⟩ := h.mid (i := ((k + 1 : ℕ) : ℤ)) (by positivity) (by push_cast; omega) hc'
          have h3 : e.tipLog w = deck 1 (e.tipLog u) := by
            refine deck_cancel (n := ((k + 1 : ℕ) : ℤ)) ?_
            rw [← hw, hc', add]; push_cast; rfl
          exact ih w (((h.order h3 hc).2 hu).trans (h1.trans h2)) hw
      exact key k u (hu.trans h2) hn'
  · exact hu.ne (hinj (by rw [hn]; simp [deck]))
  · -- the earlier point is above
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by push_cast; omega⟩
    rcases hq with ⟨h1, h2, -⟩ | ⟨-, -, hno⟩
    · clear he
      have key : ∀ k : ℕ, ∀ u < S₁, e.tipLog u ≠ deck ((k + 1 : ℕ) : ℤ) (e.tipLog q) := by
        intro k
        induction k with
        | zero => intro u hu hc'
                  exact absurd ((h.order (by simpa using hc') hc).1 hu) (not_lt.2 h1.le)
        | succ k ih =>
          intro u hu hc'
          obtain ⟨w, hw⟩ := h.mid (i := 1) zero_le_one (by push_cast; omega) hc'
          have h3 : e.tipLog w = deck ((k + 1 : ℕ) : ℤ) (e.tipLog q) := by
            refine deck_cancel (n := 1) ?_
            rw [← hw, hc', add]; congr 1; push_cast; ring
          exact ih w (((h.order hw hc).1 hu).trans (h1.trans h2)) h3
      exact key k u (hu.trans h2) hn
    · obtain ⟨w, hw⟩ := h.mid (i := (k : ℤ)) (by positivity) (by push_cast; omega) hn
      refine hno w (deck_cancel (n := (k : ℤ)) ?_)
      rw [← hw, hn, add]; push_cast; rfl

/-- **A stage of a face**: a fresh rational time at which the face is in the exterior and the last contact is `s₀, t₀`. -/
structure Stg (U : Window) (a : Ray) (C : Set ℂ) (e : PlaneRay) (q : ℚ) (s₀ t₀ : ℝ) : Prop where
  m : Mate U a q e
  fresh : ∀ u < (q : ℝ), e.η u ≠ e.η q
  lst : Lst e q s₀ t₀
  sub : C ⊆ e.exterior q

/-- **Stages after two times on the banks.** -/
theorem Rays.stage (r : Rays U a) {p : Seed} {d : SlitFace} (hd : d.valid p U a) {A B : ℝ} (hA : A ∈ Alive U a) (bA : d.between .right A)
    (hB : B ∈ Alive U a) (bB : d.between .left B) :
    ∃ (q : ℚ) (e : PlaneRay) (s₀ t₀ : ℝ), A < q ∧ B < q ∧ Stg U a (points d.C) e q s₀ t₀ ∧ d.opens = opn s₀ t₀ := by
  rcases hv : d.closes with _ | v
  · obtain ⟨T₀, s₀, t₀, z₀, F, hC, ho, T, hT, hT0⟩ := r.lfa hd hv
    obtain ⟨T₁, hT₁, h1, h2⟩ := exists_two hA hB
    obtain ⟨T₂, hT₂, h3, h4⟩ := exists_two hT₁ hT
    obtain ⟨T₃, hT₃, h5⟩ := r.later hT₂
    obtain ⟨q, h6, h7⟩ := exists_rat_btwn h5
    obtain ⟨e, m⟩ := r.mate T₃ hT₃
    have m' := m.low h7.le
    have h0 : T₀ < q := hT0.trans_le (h4.trans h6.le)
    exact ⟨q, e, s₀, t₀, (h1.trans h3).trans_lt h6, (h2.trans h3).trans_lt h6, ⟨m', F.freshE m' h0 le_rfl, F.lst q m'.live h0 e m',
      fun z hz => r.out_iff m' (hC ▸ hz) le_rfl⟩, ho⟩
  · obtain ⟨hv1, hv2, -⟩ := (hd.2.2.1 v hv).1
    obtain ⟨T, hT, h1, h2⟩ := exists_two hv1 hv2
    obtain ⟨e, m⟩ := r.mate T hT
    obtain ⟨s₀, s₁, t₀, t₁, P, ho, rfl, hC⟩ := r.of_valid hd hv m h1 h2
    have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
    have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩
    have hc := P.pinch₁
    have a1 : A < lt s₁ := bA.2 _ hv
    have b1 : B < lt t₁ := bB.2 _ hv
    have a0 : 0 < s₀ → lt s₀ < lt s₁ := fun h => (lt_lt_iff ⟨h, P.cell.slt.trans P.s1⟩ hs1).2 P.cell.slt
    have b0 : 0 < t₀ → lt t₀ < lt t₁ := fun h => (lt_lt_iff ⟨h, P.cell.tlt.trans P.t1⟩ ht1).2 P.cell.tlt
    have hne : lt s₁ ≠ lt t₁ := fun h => by
      rw [h] at hc
      have := congrArg Complex.im hc
      simp [deck, fullTurn] at this
    -- the contact times which are not after the later closing time
    have lst : ∀ q : ℝ, (q < lt s₁ ∨ q < lt t₁) → (0 < s₀ → lt s₀ ≤ q) → (0 < t₀ → lt t₀ ≤ q) → Lst e q s₀ t₀ := fun q hq h3 h4 => by
      refine ⟨⟨P.cell.s0, P.cell.slt.trans P.s1⟩, ⟨P.cell.t0, P.cell.tlt.trans P.t1⟩, h3, h4, P.cell.opening, fun s hs t ht hsq htq he => ?_⟩
      have hord := contact_le_iff m.ln.fine.line m.ln.line' m.ln.below (Ioo_subset_Icc_self hs1) (Ioo_subset_Icc_self ht1)
        (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) P.cell.closing he
      have h5 : s < s₁ := by
        rcases hq with hq | hq
        · exact (lt_lt_iff hs hs1).1 (hsq.trans_lt hq)
        · have : t < t₁ := (lt_lt_iff ht ht1).1 (htq.trans_lt hq)
          by_contra! h6
          exact absurd (hord.1 h6) (not_le.2 this)
      have h6 : s ≤ s₀ := by
        by_contra! h6
        exact P.cell.free s ⟨h6, h5⟩ t (Ioo_subset_Icc_self ht) he
      exact ⟨h6, (contact_le_iff m.ln.fine.line m.ln.line' m.ln.below (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
        P.cell.s0I P.cell.t0I he P.cell.opening).1 h6⟩
    have sub : ∀ q ≤ T, (q < lt s₁ ∨ q < lt t₁) → points d.C ⊆ e.exterior q := fun q hqT hq z hz => by
      by_contra hn
      rw [hC] at hz
      have hzT : z ∉ e.trace q := fun h => disjoint_left.1 (P.reg_trace m.ln) hz.1 (N29_6Fin.trace_mono e hqT h)
      obtain ⟨s₀', s₁', t₀', t₁', P', hz'⟩ := pocket m.ln p hzT hn
      obtain ⟨-, h3, -, h4⟩ := reg_inj m.ln P P' hz.1 hz'
      rcases hq with hq | hq
      · exact absurd (h3 ▸ P'.st) (not_le.2 hq)
      · exact absurd (h4 ▸ P'.tt) (not_le.2 hq)
    have done : ∀ X, X < max (lt s₁) (lt t₁) → ∃ q : ℚ, X < q ∧ min (lt s₁) (lt t₁) < q ∧ (q : ℝ) < max (lt s₁) (lt t₁) := fun X hX => by
      obtain ⟨q, h3, h4⟩ := exists_rat_btwn (max_lt hX (min_lt_max.2 hne))
      exact ⟨q, (le_max_left _ _).trans_lt h3, (le_max_right _ _).trans_lt h3, h4⟩
    set X₀ := max (max A B) (max (if 0 < s₀ then lt s₀ else A) (if 0 < t₀ then lt t₀ else A)) with hX₀
    have hX : X₀ < max (lt s₁) (lt t₁) := by
      refine max_lt (max_lt (a1.trans_le (le_max_left _ _)) (b1.trans_le (le_max_right _ _))) (max_lt ?_ ?_)
      · split_ifs with h
        · exact (a0 h).trans_le (le_max_left _ _)
        · exact a1.trans_le (le_max_left _ _)
      · split_ifs with h
        · exact (b0 h).trans_le (le_max_right _ _)
        · exact a1.trans_le (le_max_left _ _)
    obtain ⟨q, h3, h4, h5⟩ := done X₀ hX
    have qT : (q : ℝ) ≤ T := h5.le.trans (max_le h1 h2)
    have q1 : (0 < s₀ → lt s₀ ≤ q) := fun h => by
      have : lt s₀ ≤ X₀ := by
        have h6 : (if 0 < s₀ then lt s₀ else A) = lt s₀ := by simp [h]
        rw [← h6]; exact (le_max_left _ _).trans (le_max_right _ _)
      exact this.trans h3.le
    have q2 : (0 < t₀ → lt t₀ ≤ q) := fun h => by
      have : lt t₀ ≤ X₀ := by
        have h6 : (if 0 < t₀ then lt t₀ else A) = lt t₀ := by simp [h]
        rw [← h6]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact this.trans h3.le
    have hq := lt_max_iff.1 h5
    refine ⟨q, e, s₀, t₀, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h3, ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h3,
      ⟨m.low qT, fresh_mid m.ln hc ?_, lst q hq q1 q2, sub q qT hq⟩, ho⟩
    obtain ⟨s, hs, es⟩ := N29_5Fin.exists_lt (q : ℝ)
    rcases lt_or_gt_of_ne hne with h6 | h6
    · rw [min_eq_left h6.le] at h4; rw [max_eq_right h6.le] at h5
      refine Or.inr ⟨h4, h5, fun w hw => ?_⟩
      obtain ⟨s', hs', rfl⟩ := N29_5Fin.exists_lt w
      have h7 : lineArc e.tipLog s' = lineArc (deck 1 ∘ e.tipLog) s := by rw [lineArc_mid hs', lineArc_mid hs, es, hw]; rfl
      have h8 : s < t₁ := (lt_lt_iff hs ht1).1 (by rw [es]; exact h5)
      have h9 : s' < s₁ := (lt_lt_iff hs' hs1).1 ((m.ln.order hw hc).2 h5)
      have h10 : t₀ < s := by
        rcases P.cell.t0.eq_or_lt with h | h
        · rw [← h]; exact hs.1
        · refine (lt_lt_iff ⟨h, P.cell.tlt.trans P.t1⟩ hs).1 ?_
          rw [es]
          have : lt t₀ ≤ X₀ := by
            have h6 : (if 0 < t₀ then lt t₀ else A) = lt t₀ := by simp [h]
            rw [← h6]; exact (le_max_right _ _).trans (le_max_right _ _)
          exact this.trans_lt h3
      have h11 : s₀ < s' := by
        by_contra! h12
        exact absurd ((contact_le_iff m.ln.fine.line m.ln.line' m.ln.below (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self hs)
          P.cell.s0I P.cell.t0I h7 P.cell.opening).1 h12) (not_le.2 h10)
      exact P.cell.free s' ⟨h11, h9⟩ s (Ioo_subset_Icc_self hs) h7
    · rw [min_eq_right h6.le] at h4; rw [max_eq_left h6.le] at h5
      refine Or.inl ⟨h4, h5, fun w hw => ?_⟩
      obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt w
      have h8 : s < s₁ := (lt_lt_iff hs hs1).1 (by rw [es]; exact h5)
      have h10 : s₀ < s := by
        rcases P.cell.s0.eq_or_lt with h | h
        · rw [← h]; exact hs.1
        · refine (lt_lt_iff ⟨h, P.cell.slt.trans P.s1⟩ hs).1 ?_
          rw [es]
          have : lt s₀ ≤ X₀ := by
            have h6 : (if 0 < s₀ then lt s₀ else A) = lt s₀ := by simp [h]
            rw [← h6]; exact (le_max_left _ _).trans (le_max_right _ _)
          exact this.trans_lt h3
      exact P.cell.free s ⟨h10, h8⟩ t (Ioo_subset_Icc_self ht) (by rw [lineArc_mid hs, lineArc_mid ht, es, hw]; rfl)

end IGBlueprint.Lib.N37_4Fin
