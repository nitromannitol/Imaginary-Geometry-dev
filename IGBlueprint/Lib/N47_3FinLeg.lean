import IGBlueprint.Lib.N59_1FinTop

/-!
# Node 47.3, `ContStep`: the induction over the letters

`Legs`: a simple curve with the times at which the letters of a program change. `legs_tail`: two such curves for the same tests have the same tails after
a common piece in the first letter, when they go on together after common pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N59_1Fin

variable {A B : Curve} {a b t v e e' : ℝ}

/-- **A common piece goes on up to one of the two bounds.** -/
theorem arc_upto (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (hte : t ≤ e) (he : e ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hve : v ≤ e')
    (he' : e' ≤ 1) (h : A.part a t = B.part b v)
    (step : ∀ p ∈ Ico t e, ∀ q ∈ Ico v e', A.part a p = B.part b q → Ahead A B p q) :
    ∃ p ∈ Icc t e, ∃ q ∈ Icc v e', A.part a p = B.part b q ∧ (p = e ∨ q = e') := by
  by_contra hcon
  have key : ∀ p ∈ Icc t 1, ∀ q ∈ Icc v 1, A.part a p = B.part b q → p < e ∧ q < e' := by
    intro p hp q hq h1
    have hap : a < p := hat.trans_le hp.1
    have hbq : b < q := hbv.trans_le hq.1
    by_contra hn
    rw [not_and_or, not_lt, not_lt] at hn
    -- the first curve is at `e` before the second is at `e'`, or the other way round
    have hq' : ∀ c ∈ Icc v q, ∃ c' ∈ Icc a p, A.part a c' = B.part b c ∧ A.run c' = B.run c := fun c hc => by
      rcases hc.2.eq_or_lt with e1 | e1
      · exact ⟨p, ⟨hap.le, le_rfl⟩, by rw [e1]; exact h1, by rw [e1]; exact (arc_run h1).2⟩
      · obtain ⟨c', hc', h2, -, h3⟩ := arc_cut hA hB ha hap hp.2 hb hbq hq.2 h1 ⟨hbv.le.trans hc.1, e1⟩
        exact ⟨c', ⟨hc'.1, hc'.2.le⟩, (h3 (hbv.trans_le hc.1)).2, h2⟩
    have hp' : ∀ c ∈ Icc t p, ∃ c' ∈ Icc b q, A.part a c = B.part b c' ∧ B.run c' = A.run c := fun c hc => by
      rcases hc.2.eq_or_lt with e1 | e1
      · exact ⟨q, ⟨hbq.le, le_rfl⟩, by rw [e1]; exact h1, by rw [e1]; exact (arc_run h1).2.symm⟩
      · obtain ⟨c', hc', h2, -, h3⟩ := arc_cut hB hA hb hbq hq.2 ha hap hp.2 h1.symm ⟨hat.le.trans hc.1, e1⟩
        exact ⟨c', ⟨hc'.1, hc'.2.le⟩, (h3 (hat.trans_le hc.1)).2.symm, h2⟩
    have mv : ∀ c ∈ Icc b q, ∀ x ∈ Icc a p, A.part a x = B.part b c → t ≤ x → a < x → v ≤ c := fun c hc x hx h2 htx hax => by
      have h3 := arc_image ha hax.le (hx.2.trans hp.2) hb hc.1 (hc.2.trans hq.2) h2
      have h4 := arc_image ha hat.le (hte.trans he) hb hbv.le (hve.trans he') h
      have h5 : B.run v ∈ B.run '' Icc b c := by
        rw [← h3]
        have h6 : B.run v ∈ A.run '' Icc a t := h4 ▸ mem_image_of_mem _ ⟨hbv.le, le_rfl⟩
        exact image_mono (Icc_subset_Icc le_rfl htx) h6
      obtain ⟨y, hy, h7⟩ := h5
      have := hB ⟨hb.trans hy.1, hy.2.trans (hc.2.trans hq.2)⟩ ⟨hb.trans hbv.le, hve.trans he'⟩ h7
      exact this ▸ hy.2
    have mv' : ∀ c ∈ Icc a p, ∀ x ∈ Icc b q, A.part a c = B.part b x → v ≤ x → b < x → t ≤ c := fun c hc x hx h2 htx hax => by
      have h3 := arc_image ha hc.1 (hc.2.trans hp.2) hb hax.le (hx.2.trans hq.2) h2
      have h4 := arc_image ha hat.le (hte.trans he) hb hbv.le (hve.trans he') h
      have h5 : A.run t ∈ A.run '' Icc a c := by
        rw [h3]
        have h6 : A.run t ∈ B.run '' Icc b v := h4 ▸ mem_image_of_mem _ ⟨hat.le, le_rfl⟩
        exact image_mono (Icc_subset_Icc le_rfl htx) h6
      obtain ⟨y, hy, h7⟩ := h5
      have := hA ⟨ha.trans hy.1, hy.2.trans (hc.2.trans hp.2)⟩ ⟨ha.trans hat.le, hte.trans he⟩ h7
      exact this ▸ hy.2
    by_cases hpe : e ≤ p
    · obtain ⟨q', hq'', h2, -⟩ := hp' e ⟨hte, hpe⟩
      have h3 := mv q' hq'' e ⟨hat.le.trans hte, hpe⟩ h2 hte (hat.trans_le hte)
      by_cases h4 : q' ≤ e'
      · exact hcon ⟨e, ⟨hte, le_rfl⟩, q', ⟨h3, h4⟩, h2, Or.inl rfl⟩
      · have h5 : e' ≤ q := (not_le.1 h4).le.trans hq''.2
        obtain ⟨p', hp'', h6, h7⟩ := hq' e' ⟨hve, h5⟩
        have h8 := mv' p' hp'' e' ⟨hbv.le.trans hve, h5⟩ h6 hve (hbv.trans_le hve)
        refine hcon ⟨p', ⟨h8, ?_⟩, e', ⟨hve, le_rfl⟩, h6, Or.inr rfl⟩
        have h9 := arc_image ha (hat.le.trans hte) he hb hq''.1 (hq''.2.trans hq.2) h2
        have h10 : A.run p' ∈ A.run '' Icc a e := by
          rw [h9, h7]; exact mem_image_of_mem _ ⟨hbv.le.trans hve, (not_le.1 h4).le⟩
        obtain ⟨y, hy, h11⟩ := h10
        have := hA ⟨ha.trans hy.1, hy.2.trans he⟩ ⟨ha.trans hp''.1, hp''.2.trans hp.2⟩ h11
        exact this ▸ hy.2
    · have h5 : e' ≤ q := hn.resolve_left hpe
      obtain ⟨p', hp'', h6, -⟩ := hq' e' ⟨hve, h5⟩
      have h8 := mv' p' hp'' e' ⟨hbv.le.trans hve, h5⟩ h6 hve (hbv.trans_le hve)
      exact hcon ⟨p', ⟨h8, hp''.2.trans (not_le.1 hpe).le⟩, e', ⟨hve, le_rfl⟩, h6, Or.inr rfl⟩
  obtain ⟨p, hp, q, hq, h1, h2⟩ := arc_all hA hB ha hat (hte.trans he) hb hbv (hve.trans he') h fun p hp q hq h1 => by
    obtain ⟨h2, h3⟩ := key p ⟨hp.1, hp.2.le⟩ q ⟨hq.1, hq.2.le⟩ h1
    obtain ⟨p', hp', q', hq', h4⟩ := step p ⟨hp.1, h2⟩ q ⟨hq.1, h3⟩ h1
    exact ⟨p', hp', q', hq', arc_glue hA hB ha (hat.trans_le hp.1) hp'.1.le hp'.2 hb (hbv.trans_le hq.1) hq'.1.le hq'.2 h1 h4⟩
  obtain ⟨h3, h4⟩ := key p hp q hq h1
  rcases h2 with h2 | h2
  · linarith
  · linarith

/-- A simple curve with the times at which the letters change. The letter `j` ends at the first visit of `aim j`, or at the pole. -/
structure Legs (P : Curve) (T : ℕ → ℝ) (aim : ℕ → Set Sph) (J : ℕ) : Prop where
  simple : P.Simple
  zero : T 0 = 0
  last : T J = 1
  mono : Monotone T
  le_one : ∀ j, T j ≤ 1
  miss : ∀ j < J, ∀ t ∈ Ico (T j) (T (j + 1)), P.run t ∉ aim j
  hit : ∀ j < J, P.run (T (j + 1)) ∈ aim j ∨ (T (j + 1) = 1 ∧ P.run 1 = pole)
  pole : ∀ t ∈ Icc (0 : ℝ) 1, P.run t = pole → t = 1

variable {P Q : Curve} {T T' : ℕ → ℝ} {aim : ℕ → Set Sph} {J : ℕ}

theorem Legs.nonneg (h : Legs P T aim J) (j : ℕ) : 0 ≤ T j := h.zero ▸ h.mono (Nat.zero_le j)

/-- **The tails of two programs.** -/
theorem legs_tail (hP : Legs P T aim J) (hQ : Legs Q T' aim J) (hJ : 0 < J) {Comp : Sph → Prop}
    (inner : ∀ j < J, ∀ t ∈ Ioo (T j) (T (j + 1)), ∀ v ∈ Ioo (T' j) (T' (j + 1)), Meet P Q t v → Ahead P Q t v)
    (comp : ∀ j < J, ∀ t ∈ Ioc (T j) (T (j + 1)), ∀ v ∈ Ioc (T' j) (T' (j + 1)), Meet P Q t v → Comp (P.run t))
    (start : ∀ j < J, 0 < T j → 0 < T' j → T j < T (j + 1) → T' j < T' (j + 1) → Meet P Q (T j) (T' j) → Comp (P.run (T j)) →
      (∀ i, 1 ≤ i → i ≤ j → (T i = T j ↔ T' i = T' j)) → Ahead P Q (T j) (T' j))
    {s s' r r' : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ T 1) (hr : 0 < r) (hrr : r < r') (hr' : r' ≤ T' 1) (h : P.part s s' = Q.part r r') :
    P.part s 1 = Q.part r 1 := by
  -- one letter
  have leg : ∀ j < J, ∀ t v, s < t → r < v → T j ≤ t → T' j ≤ v → t ≤ T (j + 1) → v ≤ T' (j + 1) → T j < T (j + 1) → T' j < T' (j + 1) →
      P.part s t = Q.part r v → (∀ p ∈ Ico t (T (j + 1)), ∀ q ∈ Ico v (T' (j + 1)), P.part s p = Q.part r q → Ahead P Q p q) →
      P.part s (T (j + 1)) = Q.part r (T' (j + 1)) := by
    intro j hj t v hst hrv ht hv ht1 hv1 hT hT' h1 hstep
    obtain ⟨p, hp, q, hq, h2, h3⟩ := arc_upto hP.simple hQ.simple hs.le hst ht1 (hP.le_one _) hr.le hrv hv1 (hQ.le_one _) h1 hstep
    have hrun := (arc_run h2).2
    have p0 : p ∈ Icc (0 : ℝ) 1 := ⟨hs.le.trans (hst.le.trans hp.1), hp.2.trans (hP.le_one _)⟩
    have q0 : q ∈ Icc (0 : ℝ) 1 := ⟨hr.le.trans (hrv.le.trans hq.1), hq.2.trans (hQ.le_one _)⟩
    have key : p = T (j + 1) ∧ q = T' (j + 1) := by
      rcases h3 with e | e
      · refine ⟨e, ?_⟩
        rcases hP.hit j hj with h4 | ⟨h4, h5⟩
        · by_contra hn
          exact hQ.miss j hj q ⟨hv.trans hq.1, lt_of_le_of_ne hq.2 hn⟩ (by rw [← hrun, e]; exact h4)
        · have h6 := hQ.pole q q0 (by rw [← hrun, e, h4, h5])
          exact le_antisymm hq.2 (h6 ▸ hQ.le_one _)
      · refine ⟨?_, e⟩
        rcases hQ.hit j hj with h4 | ⟨h4, h5⟩
        · by_contra hn
          exact hP.miss j hj p ⟨ht.trans hp.1, lt_of_le_of_ne hp.2 hn⟩ (by rw [hrun, e]; exact h4)
        · have h6 := hP.pole p p0 (by rw [hrun, e, h4, h5])
          exact le_antisymm hp.2 (h6 ▸ hP.le_one _)
    rw [← key.1, ← key.2]; exact h2
  have claim : ∀ j, j < J → s < T (j + 1) ∧ r < T' (j + 1) ∧ P.part s (T (j + 1)) = Q.part r (T' (j + 1)) ∧
      (Comp (P.run (T (j + 1)))) ∧ ∀ i, 1 ≤ i → i ≤ j + 1 → P.run (T i) = Q.run (T' i) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : T 0 < T (0 + 1) := by rw [hP.zero]; exact hs.trans (hss.trans_le hs')
      have h2 : T' 0 < T' (0 + 1) := by rw [hQ.zero]; exact hr.trans (hrr.trans_le hr')
      have h3 := leg 0 hj s' r' hss hrr (by rw [hP.zero]; exact (hs.trans hss).le) (by rw [hQ.zero]; exact (hr.trans hrr).le) hs' hr' h1 h2 h
        fun p hp q hq h4 => inner 0 hj p ⟨by rw [hP.zero]; exact hs.trans (hss.trans_le hp.1), hp.2⟩ q
          ⟨by rw [hQ.zero]; exact hr.trans (hrr.trans_le hq.1), hq.2⟩ ⟨s, ⟨hs.le, hss.trans_le hp.1⟩, r, ⟨hr.le, hrr.trans_le hq.1⟩, h4⟩
      have h5 := hss.trans_le hs'
      have h6 := hrr.trans_le hr'
      exact ⟨h5, h6, h3, comp 0 hj _ ⟨h1, le_rfl⟩ _ ⟨h2, le_rfl⟩ ⟨s, ⟨hs.le, h5⟩, r, ⟨hr.le, h6⟩, h3⟩,
        fun i hi hi' => by obtain rfl : i = 0 + 1 := le_antisymm hi' hi; exact (arc_run h3).2⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3, h4, hall⟩ := ih (Nat.lt_of_succ_lt hj)
      have more : P.run (T (j + 1 + 1)) = Q.run (T' (j + 1 + 1)) → ∀ i, 1 ≤ i → i ≤ j + 1 + 1 → P.run (T i) = Q.run (T' i) := fun h i hi hi' => by
        rcases hi'.eq_or_lt with e | e
        · rw [e]; exact h
        · exact hall i hi (Nat.lt_succ_iff.1 e)
      have hrun := (arc_run h3).2
      have m1 := hP.mono (Nat.le_succ (j + 1))
      have m2 := hQ.mono (Nat.le_succ (j + 1))
      by_cases ha : P.run (T (j + 1)) ∈ aim (j + 1)
      · have e1 : T (j + 1 + 1) = T (j + 1) := by
          by_contra hn
          exact hP.miss (j + 1) hj _ ⟨le_rfl, lt_of_le_of_ne m1 (Ne.symm hn)⟩ ha
        have e2 : T' (j + 1 + 1) = T' (j + 1) := by
          by_contra hn
          exact hQ.miss (j + 1) hj _ ⟨le_rfl, lt_of_le_of_ne m2 (Ne.symm hn)⟩ (hrun ▸ ha)
        refine ⟨by rwa [e1], by rwa [e2], by rwa [e1, e2], by rwa [e1], more (by rw [e1, e2]; exact hrun)⟩
      by_cases hp : P.run (T (j + 1)) = IGBlueprint.pole
      · have e1 := hP.pole _ ⟨hP.nonneg _, hP.le_one _⟩ hp
        have e2 := hQ.pole _ ⟨hQ.nonneg _, hQ.le_one _⟩ (hrun ▸ hp)
        have e3 : T (j + 1 + 1) = T (j + 1) := le_antisymm (by rw [e1]; exact hP.le_one _) m1
        have e4 : T' (j + 1 + 1) = T' (j + 1) := le_antisymm (by rw [e2]; exact hQ.le_one _) m2
        refine ⟨by rwa [e3], by rwa [e4], by rwa [e3, e4], by rwa [e3], more (by rw [e3, e4]; exact hrun)⟩
      have l1 : T (j + 1) < T (j + 1 + 1) := lt_of_le_of_ne m1 fun e => by
        rcases hP.hit (j + 1) hj with h5 | ⟨h5, h6⟩
        · exact ha (by rw [e]; exact h5)
        · exact hp (by rw [e, h5]; exact h6)
      have l2 : T' (j + 1) < T' (j + 1 + 1) := lt_of_le_of_ne m2 fun e => by
        rcases hQ.hit (j + 1) hj with h5 | ⟨h5, h6⟩
        · exact ha (by rw [hrun, e]; exact h5)
        · exact hp (by rw [hrun, e, h5]; exact h6)
      have hm : Meet P Q (T (j + 1)) (T' (j + 1)) := ⟨s, ⟨hs.le, h1⟩, r, ⟨hr.le, h2⟩, h3⟩
      have h5 := leg (j + 1) hj _ _ h1 h2 le_rfl le_rfl m1 m2 l1 l2 h3 fun p hp q hq h6 => by
        have hsp := h1.trans_le hp.1
        have hrq := h2.trans_le hq.1
        have same : p = T (j + 1) ↔ q = T' (j + 1) := by
          have r1 := (arc_run h6).2
          constructor
          · intro e
            refine hQ.simple ⟨hr.le.trans hrq.le, hq.2.le.trans (hQ.le_one _)⟩ ⟨hQ.nonneg _, hQ.le_one _⟩ ?_
            rw [← r1, e, hrun]
          · intro e
            refine hP.simple ⟨hs.le.trans hsp.le, hp.2.le.trans (hP.le_one _)⟩ ⟨hP.nonneg _, hP.le_one _⟩ ?_
            rw [r1, e, hrun]
        rcases hp.1.eq_or_lt with e | e
        · have e2 := same.1 e.symm
          rw [← e, e2]
          refine start (j + 1) hj (hs.trans h1) (hr.trans h2) l1 l2 hm h4 fun i hi hi' => ⟨fun e3 => ?_, fun e3 => ?_⟩
          · refine hQ.simple ⟨hQ.nonneg _, hQ.le_one _⟩ ⟨hQ.nonneg _, hQ.le_one _⟩ ?_
            rw [← hall i hi hi', e3, hrun]
          · refine hP.simple ⟨hP.nonneg _, hP.le_one _⟩ ⟨hP.nonneg _, hP.le_one _⟩ ?_
            rw [hall i hi hi', e3, hrun]
        · have e2 : T' (j + 1) < q := lt_of_le_of_ne hq.1 fun e' => e.ne' (same.2 e'.symm)
          exact inner (j + 1) hj p ⟨e, hp.2⟩ q ⟨e2, hq.2⟩ ⟨s, ⟨hs.le, hsp⟩, r, ⟨hr.le, hrq⟩, h6⟩
      have h7 := h1.trans l1
      have h8 := h2.trans l2
      exact ⟨h7, h8, h5, comp (j + 1) hj _ ⟨l1, le_rfl⟩ _ ⟨l2, le_rfl⟩ ⟨s, ⟨hs.le, h7⟩, r, ⟨hr.le, h8⟩, h5⟩, more (arc_run h5).2⟩
  obtain ⟨-, -, h1, -, -⟩ := claim (J - 1) (by omega)
  rw [Nat.sub_add_cancel hJ, hP.last, hQ.last] at h1
  exact h1

end IGBlueprint.Lib.N47_3Fin
